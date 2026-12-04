#!/usr/bin/env python3
"""Audit and measure the same PLean scaffold across all benchmark backends.

Use --prepare-only to inspect evidence before running. Each completed file is
checkpointed; --resume never repeats a completed measurement. No Lake calls,
source edits, dependency resolution, or parallel measurements occur in a run.
"""
import argparse
from collections import Counter
import csv
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time
import zipfile

ROOT = Path(__file__).resolve().parent.parent
LANES = ['crush-portfolio', 'crush-verify', 'crush-cpc', 'auto', 'grind', 'duper', 'smt-only',
         'hammer']
# Measured only when `--lanes` names them.
OPTIONAL_LANES = ['crush-alethe']
FILES = ['ClockBound', 'Consensus', 'DistributedLock', 'LockServer', 'PingPongAuto',
         'PingPongTrivial', 'RingLeader', 'ShardedKV', 'TwoPhaseCommit']
COMMON = ['-DElab.async=false', '-DmaxHeartbeats=1000000', '-DmaxRecDepth=1000000',
          '-Dpverify.cache=false', '-Dpverify.profile=true']
MEASURE_COLS = ['suite', 'lane', 'repeat', 'vc_key', 'status', 'category', 'milliseconds', 'message']
PROFILE_COLS = ['suite', 'lane', 'repeat', 'vc_key', 'declaration', 'goal_hash', 'outcome',
                'replay', 'detail', 'total_nanos', 'phases', 'metrics']


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def dump(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n')


def threads(lane):
    # One task worker per lane, except LeanHammer: it races its strategies as
    # pool tasks and waits on them, which deadlocks with a single worker. It
    # keeps Lean's default worker count, as in Curated and the corpora.
    return [] if lane == 'hammer' else ['-j1']


def options(lane):
    if lane.startswith('crush-'):
        trust = 'trust' if lane == 'crush-verify' else 'reconstruct'
        # A strict lane counts certificate replay alone, in its own format. The
        # portfolio is Crush's default mode: CPC replay, then core-guided
        # reconstruction, then a retry with an Alethe certificate.
        strict = {'crush-alethe': 'alethe', 'crush-cpc': 'cpc'}
        replay = strict.get(lane, 'auto')
        return ['-Dpverify.benchmark.backend=crush', '-Dcrush.backend=cvc5', '-Dcrush.timeout=5',
                '-Dcrush.trust=' + trust, '-Dcrush.reconstruct=' + replay,
                '-Dcrush.reconstruct.fallback=' + ('false' if lane in strict else 'true'),
                '-Dcrush.inst.fuel=0', '-Dcrush.profile=true', '-Dcrush.profile.machine=true']
    # lean-auto's monomorphizer serves lean-auto, lean-smt (`+mono`) and
    # LeanHammer alike; all three skip terms it cannot handle rather than fail.
    mono = ['-Dauto.mono.ignoreNonQuasiHigherOrder=true']
    if lane == 'auto':
        # Solver, timeout and trust are fixed in the modern dispatcher.
        return ['-Dpverify.benchmark.backend=auto', *mono]
    if lane == 'duper':
        return ['-Dpverify.benchmark.backend=duper', '-Dduper.maxSaturationTime=5']
    if lane == 'hammer':
        # Five seconds per solver call and no cap on the whole call, as for the
        # other lanes; `hammer` uses the local context itself.
        return ['-Dpverify.benchmark.backend=hammer', '-Dhammer.solverTimeoutDefault=5',
                '-Dhammer.wallclockTimeoutDefault=0', *mono]
    if lane == 'smt-only':
        return ['-Dpverify.benchmark.backend=smt', *mono]
    return ['-Dpverify.benchmark.backend=' + lane]


def read_tsv(path):
    with path.open() as stream:
        return list(csv.DictReader(stream, delimiter='\t'))


def expected_vc_keys(archive=None):
    """Read the shipped cohort without requiring an extracted local dataset."""
    archive = archive or ROOT / 'scripts/benchmark-data/eval-data.zip'
    with zipfile.ZipFile(archive) as source:
        with source.open('plean/measurements.tsv') as stream:
            rows = csv.DictReader(io.TextIOWrapper(stream, encoding='utf-8'), delimiter='\t')
            keys = {r['vc_key'] for r in rows}
    if len(keys) != 192:
        raise ValueError(f'expected 192 archived VC identities, found {len(keys)}')
    if {k.split('|', 1)[0] for k in keys} != {f'Examples/{stem}.lean' for stem in FILES}:
        raise ValueError('archived VC files differ from the pinned PLean corpus')
    return keys


def write_tsv(path, columns, rows):
    with path.open('w', newline='') as stream:
        writer = csv.DictWriter(stream, fieldnames=columns, delimiter='\t', lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)


def audit(config):
    modern, auto = (Path(config[k]['tree']) for k in ['modern', 'auto'])
    exceptions = {'PLean/Verify/BenchBackend.lean', 'PLean/Verify/CexParse.lean', 'PLean/Verify/CexModel.lean'}
    equal, different = {}, {}
    for source in sorted((modern / 'PLean').rglob('*.lean')):
        relative = str(source.relative_to(modern))
        a, b = digest(source), digest(auto / relative)
        if a == b:
            equal[relative] = a
        else:
            different[relative] = {'modern': a, 'auto': b}
    if set(different) != exceptions:
        raise ValueError(f'unexpected source differences: {set(different) ^ exceptions}')
    spec = importlib.util.spec_from_file_location('ablation', ROOT / 'scripts/prepare-plean-backend-only.py')
    ablation = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(ablation)
    code = ablation.code_mask((modern / 'PLean/Verify/Tactic.lean').read_text())
    if set(re.findall(r'\b\w+\b', code)) & ablation.AUXILIARY:
        raise ValueError('auxiliary closing tactic remains in the shared scaffold')
    for scaffold in ['pverify_split_smt', 'pverify_split_ite_smt', 'pverify_structural_smt', 'pverify_frame_walk']:
        if scaffold not in code:
            raise ValueError(f'missing scaffold: {scaffold}')
    if digest(auto / 'Loom/SMT.lean') != digest(Path(config['original_auto_loom']) / 'Loom/SMT.lean'):
        raise ValueError('Loom source has been changed')
    for file in FILES:
        if digest(modern / f'Examples/{file}.lean') != digest(auto / f'Examples/{file}.lean'):
            raise ValueError(f'benchmark source differs: {file}')
    return {'policy': 'shared-backend-only-scaffolds-v2', 'identical_source_files': equal,
            'permitted_backend_and_diagnostic_adapters': different,
            'loom_smt_source_unchanged': True, 'common_lean_options': COMMON,
            'lanes': {lane: threads(lane) + options(lane) for lane in LANES + OPTIONAL_LANES},
            'success_criterion': 'final PLean obligation proof contains no sorry; provenance reported separately',
            'timing': 'whole obligation tactic, including failed attempts; excludes VC-type logging',
            'versions': 'every backend runs in the Lean 4.32.2 environment'}


def prepare(config, out):
    out.mkdir(parents=True, exist_ok=False)
    evidence = audit(config)
    dump(out / 'scaffold-audit.json', evidence)
    dump(out / 'config.json', config)
    snapshots = out / 'sources'
    snapshots.mkdir()
    for variant in ['modern', 'auto']:
        tree = Path(config[variant]['tree'])
        for relative in [*evidence['identical_source_files'], *evidence['permitted_backend_and_diagnostic_adapters']]:
            target = snapshots / variant / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(tree / relative, target)
    generated = out / 'generated'
    generated.mkdir()
    for file in FILES:
        target = generated / f'{file}.lean'
        source = Path(config['modern']['tree']) / f'Examples/{file}.lean'
        env = dict(os.environ, PLEAN_LIBRARY_ONLY='true', MAX_HEARTBEATS='1000000')
        subprocess.run(['bash', '-c', 'source "$1"; write_benchmark_file "$2" "$3" grind',
                        'generate', str(ROOT / 'scripts/benchmark-plean.sh'), str(source), str(target)], env=env, check=True)
        # All lanes consume this same file. Backend options are supplied only
        # on the compiler command line; remove corpus-specific solver settings.
        text = re.sub(r'^set_option (?:crush|loom|auto|duper)\.[^\n]*\n', '', target.read_text(), flags=re.M)
        target.write_text(text)
    evidence['generated_source_sha256'] = {p.name: digest(p) for p in generated.glob('*.lean')}
    dump(out / 'scaffold-audit.json', evidence)
    print(json.dumps({'audit': str(out / 'scaffold-audit.json'),
                      'identical_lean_sources': len(evidence['identical_source_files']),
                      'tactic_sha256': evidence['identical_source_files']['PLean/Verify/Tactic.lean'],
                      'obligation_sha256': evidence['identical_source_files']['PLean/Verify/Obligation.lean']}, indent=2), flush=True)


def parse_log(text, lane, file, expected):
    times, provenance, categories, passed, types, profiles = {}, {}, {}, set(), {}, []
    diagnostics = {}
    for line in text.splitlines():
        if '[SMT]' in line:
            for name in expected:
                if re.search(r'(?<![\w.])' + re.escape(name) + r'(?![\w.])', line):
                    passed.add(name)
        if 'PLEAN_TIME\t' in line:
            _, name, nanos = line[line.index('PLEAN_TIME\t'):].split('\t')
            times[name] = int(nanos)
        if 'PLEAN_BENCH\t' in line:
            _, name, nanos, origin = line[line.index('PLEAN_BENCH\t'):].split('\t')
            provenance[name] = origin
        if 'PLEAN_DIAG\t' in line:
            fields = line[line.index('PLEAN_DIAG\t'):].split('\t', 3)
            categories[fields[1]] = fields[2]
            diagnostics[fields[1]] = fields[3].strip() if len(fields) > 3 else ''
        if 'PLEAN_VC_TYPE\t' in line:
            _, name, ty = line[line.index('PLEAN_VC_TYPE\t'):].split('\t', 2)
            types[name] = ty
        if 'CRUSH_PROFILE\t' in line:
            parts = line[line.index('CRUSH_PROFILE\t'):].split('\t')
            if len(parts) != 10:
                raise ValueError(f'bad profile record: {parts[:4]}')
            profiles.append(dict(zip(PROFILE_COLS, ['plean', lane, '1', file + '|' + parts[2], *parts[2:]])))
    if set(times) != set(expected):
        raise ValueError(f'{lane}/{file}: VC set differs: {set(times) ^ set(expected)}')
    rows = []
    for name in sorted(expected):
        origin = provenance.get(name, 'not-entered')
        success = name in passed
        if success != (origin in ['backend', 'scaffold']):
            raise ValueError(f'final outcome/provenance mismatch: {lane}/{name}/{origin}')
        # A failure records the backend's diagnostic after its provenance.
        message = origin if success or not diagnostics.get(name) else f'{origin}: {diagnostics[name]}'
        rows.append(dict(zip(MEASURE_COLS, ['plean', lane, '1', file + '|' + name,
                    'pass' if success else 'fail', '-' if success else categories.get(name, 'tactic'),
                    f'{times[name]/1e6:.3f}', message])))
    return {'rows': rows, 'profiles': profiles, 'vc_types': types}


def consolidate(out):
    results = [json.loads(p.read_text()) for p in sorted((out / 'checkpoints').glob('*.json'))]
    rows = [row for result in results for row in result['rows']]
    profiles = [row for result in results for row in result['profiles']]
    write_tsv(out / 'measurements.tsv', MEASURE_COLS, rows)
    write_tsv(out / 'profile-events.tsv', PROFILE_COLS, profiles)
    summary = []
    measured = {r['lane'] for r in rows}
    for lane in LANES + [lane for lane in OPTIONAL_LANES if lane in measured]:
        selected = [r for r in rows if r['lane'] == lane]
        counts = Counter(r['message'] for r in selected)
        summary.append({'lane': lane, 'attempted': len(selected),
                        'passed': sum(r['status'] == 'pass' for r in selected),
                        'backend_proofs': counts['backend'], 'scaffold_proofs': counts['scaffold']})
    write_tsv(out / 'summary.tsv', list(summary[0]), summary)
    return summary


def reclaim_finished_builds(config, out, root, released):
    """Drop owned build outputs only after all users of that variant finish.

    Keep source trees for the existing resume audit. External environments,
    toolchains, solver installations, logs and checkpoints are never deleted.
    """
    root = root.resolve()
    manifest = json.loads((root / 'provisioning-manifest.json').read_text())
    if not (root / 'setup-identity.json').is_file() or manifest['config'] != config:
        raise ValueError('cleanup requires this dataset\'s provisioned environment')

    def remove(path):
        if not path.exists():
            return
        if path.is_symlink() or not path.resolve().is_relative_to(root) or path.resolve() == root:
            raise ValueError(f'refusing cleanup outside owned environment: {path}')
        shutil.rmtree(path)
        print(f'Reclaimed completed build outputs: {path}', flush=True)

    checkpoints_by_variant = {}
    for variant in ['auto', 'modern']:
        lanes = LANES if variant == 'modern' else []
        checkpoints_by_variant[variant] = [out / 'checkpoints' / f'{lane}-{stem}.json'
                                           for lane in lanes for stem in FILES]
    finished = {v for v, paths in checkpoints_by_variant.items() if all(p.is_file() for p in paths)}
    for variant in finished - released:
        # A failed proof is a completed measurement, but an absent/corrupt log
        # is not sufficient evidence to discard its build environment.
        for checkpoint in checkpoints_by_variant[variant]:
            result = json.loads(checkpoint.read_text())
            log = out / 'logs' / (checkpoint.stem + '.log')
            if digest(log) != result['log_sha256']:
                raise ValueError(f'checkpoint/log mismatch before cleanup: {checkpoint}')
    for variant in ['auto', 'modern']:
        if variant not in finished or variant in released:
            continue
        tree = Path(config[variant]['tree'])
        expected_tree = root / ('modern' if variant == 'modern' else 'auto-compat')
        if tree.resolve() != expected_tree:
            raise ValueError(f'not an owned {variant} build: {tree}')
        dependency_root = root / 'dependencies' / variant
        builds = [tree / '.lake/build', *[p / 'build' for p in dependency_root.rglob('.lake')]]
        # Be conservative if a custom config shares an import root or native
        # library with a variant whose measurements still need it.
        other = 'auto' if variant == 'modern' else 'modern'
        live = [] if other in finished else [
            Path(p).resolve() for p in
            [config[other]['tree'], *config[other]['lean_path'].split(os.pathsep),
             *config[other].get('dynlibs', [])] if p]
        retained = False
        for build in sorted(set(builds), key=lambda p: len(p.parts)):
            if any(p == build.resolve() or p.is_relative_to(build.resolve())
                   or build.resolve().is_relative_to(p) for p in live):
                print(f'Keeping shared build outputs: {build}', flush=True)
                retained = True
                continue
            remove(build)
        if not retained:
            released.add(variant)


def run(config, out, reclaim_builds=None, lanes=None):
    recorded = json.loads((out / 'scaffold-audit.json').read_text())
    current = audit(config)
    if any(current[k] != recorded[k] for k in current):
        raise ValueError('source/options changed after preflight audit')
    for name, expected_hash in recorded['generated_source_sha256'].items():
        if digest(out / 'generated' / name) != expected_hash:
            raise ValueError(f'generated source changed: {name}')
    keys = expected_vc_keys()
    for folder in ['checkpoints', 'logs']:
        (out / folder).mkdir(exist_ok=True)
    released = set()
    if reclaim_builds is not None:
        reclaim_finished_builds(config, out, reclaim_builds, released)
    env = dict(os.environ)
    env.pop('PLEAN_BENCH_VCS', None)
    env['PATH'] = config['solver_bin_dir'] + os.pathsep + env['PATH']
    lanes = lanes or LANES
    for lane in lanes:
        settings = config['modern']
        env['LEAN_PATH'] = settings['lean_path']
        for stem in FILES:
            checkpoint = out / 'checkpoints' / f'{lane}-{stem}.json'
            if checkpoint.exists():
                print(f'Reusing completed {lane}/{stem}', flush=True)
                continue
            file = f'Examples/{stem}.lean'
            expected = {key.split('|', 1)[1] for key in keys if key.split('|', 1)[0] == file}
            command = [settings['lean'], *['--load-dynlib=' + p for p in settings.get('dynlibs', [])],
                       *COMMON, *threads(lane), *options(lane),
                       str(out / 'generated' / f'{stem}.lean')]
            log = out / 'logs' / f'{lane}-{stem}.log'
            print(f'Starting {lane}/{stem} ({len(expected)} VCs)', flush=True)
            start = time.monotonic()
            with log.open('w') as stream:
                process = subprocess.run(command, cwd=settings['tree'], env=env, stdout=stream, stderr=subprocess.STDOUT)
            elapsed = time.monotonic() - start
            if process.returncode:
                raise RuntimeError(f'Lean invocation failed ({process.returncode}); inspect {log}')
            result = parse_log(log.read_text(), lane, file, expected)
            result.update(command=command, wall_seconds=elapsed, log_sha256=digest(log))
            dump(checkpoint, result)
            consolidate(out)
            print(f'Finished {lane}/{stem}: {sum(r["status"] == "pass" for r in result["rows"])}/{len(expected)}; {elapsed:.1f}s', flush=True)
        if reclaim_builds is not None:
            reclaim_finished_builds(config, out, reclaim_builds, released)
    summary = consolidate(out)
    if any(row['attempted'] != 192 for row in summary if row['lane'] in lanes):
        raise RuntimeError('incomplete benchmark')
    # A lane subset is complete for those lanes only; the others stay resumable.
    status = 'complete' if lanes == LANES else 'complete for ' + ', '.join(lanes)
    dump(out / 'completion.json', {'status': status, 'summary': summary})
    print(json.dumps(summary, indent=2), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--config', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--prepare-only', action='store_true')
    parser.add_argument('--resume', action='store_true')
    parser.add_argument('--reclaim-builds', type=Path,
                        help='release this owned setup directory\'s builds after their last lane')
    parser.add_argument('--lanes', help='comma-separated lanes to measure, in the given order; '
                        'default: every lane but the optional crush-alethe. --resume adds '
                        'the rest later.')
    args = parser.parse_args()
    lanes = args.lanes.split(',') if args.lanes else None
    known = LANES + OPTIONAL_LANES
    if lanes and (set(lanes) - set(known) or len(set(lanes)) != len(lanes)):
        parser.error(f'--lanes takes distinct names from: {", ".join(known)}')
    if lanes and args.reclaim_builds:
        parser.error('--reclaim-builds needs every lane; a subset leaves builds in use')
    config = json.loads(args.config.read_text())
    out = args.out.resolve()
    if not args.resume:
        prepare(config, out)
    if not args.prepare_only:
        run(config, out, args.reclaim_builds, lanes)


if __name__ == '__main__':
    main()
