# Table 4: replay implementation size

From the repository root, using Python 3.10 or later (no dependencies):

```sh
python3 scripts/count_replay_effort.py
python3 scripts/count_replay_effort.py --format latex
python3 scripts/count_replay_effort.py --format json
python3 scripts/count_replay_effort.py --protocol cpc --format latex
```

The default output is three tables: the extensions registered for Alethe, the
extensions registered for CPC, and the part both tables count. `--protocol`
(`alethe`, `cpc` or `shared`) prints one of them. The Alethe and CPC tables
overlap, so their totals do not add up to the size of the code: Alethe plus CPC
minus the shared table does. LaTeX output is one includable table per protocol,
not a standalone document. JSON gives the current Git revision, the totals of
each table, and an audit of every fenced region: file, line range, protocols,
category, LoC, and handler count. The script reads the working tree;
uncommitted changes affect the result. Use `--source /path/to/lean-crush` to
inspect another annotated checkout.

## Scope and units

The extension code is in `Crush/Solver/Replay/ReplayRules.lean`,
`Crush/Solver/Replay/ArithmeticRules.lean`, `Crush/Solver/CPC/ReplayRules.lean`,
`Crush/Solver/Alethe/BitBlast.lean` and `Crush/Solver/Alethe/BitBlastRules.lean`.

- **Handlers:** one `register_replay_rule` command (or the older
  `register_crush_replay rule`) or one declaration annotated with
  `@[crush_replay_rule ...]`. A command matching several solver rule names
  counts once, and so does a declaration with several attributes. The count is
  detected from code, not specified in a fence. The option-gated trusted
  bitvector handler is included, as in the paper's table; this is a source
  inventory, not a count of handlers exercised by the experiments.
- **Protocols:** a registration names its certificate formats:
  `register_replay_rule Alethe | CPC` registers for both, and an attribute
  without a format registers for Alethe. A handler registered for both formats
  counts whole in each table, including the pattern lines of the other format.
- **Handler LoC:** nonblank, noncomment physical lines in handler regions,
  including attributes, signatures, registration syntax, and proof bodies.
- **Lemma LoC:** the paper table's name for supporting-code LoC. It includes
  helper definitions, metaprograms, tactics, structures, instances, and
  supporting lemmas and their proofs, not just theorem declarations. Each source
  line is counted once per table even if several handlers use it. Supporting
  code belongs to the protocols whose handlers use it.
- **Total:** Handler LoC plus Lemma LoC.
- **Categories:** a handler's category follows the family of the solver rule it
  replays, so `quant-dt-split` is under Quantifiers and the `dt-*` rules under
  Datatypes. Arrays and Datatypes have CPC handlers only.

Outside this inventory: imports and namespace/open commands; the shared replay
engine and protocol dispatch, which is `Engine.lean`, the structural assumption
bridge it calls (`Bridge.lean`), the propositional skeleton
(`PropSkeleton.lean`) and the rule-specific fallback tactics (`protocolHint?`);
the certificate parsers; term-decoder registrations; tests; and lemmas of the
standard library or of the array encoding (`FinArrayView`). Supporting
declarations that the paper's inventory included remain included even when only
protocol dispatch uses them now; they belong to the protocols whose rules that
dispatch names.

## Fences

```lean
-- table4:begin alethe+cpc arithmetic lemma arithmetic-support
private theorem exampleLemma : True := by
  trivial
-- table4:end arithmetic-support

-- table4:begin alethe+cpc logic handler logical-rules
register_replay_rule Alethe | CPC low <<
  (refl ..) => by rfl
>>
-- table4:end logical-rules

-- table4:begin cpc quantifiers handler skolemize
@[crush_replay_rule CPC "skolemize"]
private def replaySkolemization : ReplayRuleHandler := fun ctx => do
  return none
-- table4:end skolemize
```

A begin fence gives the protocols (`alethe`, `cpc` or `alethe+cpc`), the
category, the kind and a name. Categories are `assumptions`, `logic`,
`quantifiers`, `arithmetic`, `bitvectors`, `strings`, `arrays`, and
`datatypes`. The kind is `handler` or `lemma`. Names must be unique within a
file. Regions may group adjacent declarations, but cannot nest or overlap. Put
markers on their own lines. Nested Lean comments and quoted literals are handled
when counting; the fences themselves do not count as LoC. A fence without
protocols, as in the paper's annotated source, is Alethe's.

The script scans all Lean files under `Crush` and rejects rule registrations
outside handler fences, registrations inside lemma fences, a registration whose
formats differ from its fence's protocols, malformed or unclosed fences, unknown
protocols or categories, duplicate names, and empty regions. A handler region
therefore holds registrations for one set of formats; split it where the set
changes. Helper dependencies are not inferred: when adding supporting code,
include it in a fence with the protocols of the handlers that use it.

## Comparison with the paper's table

The paper's table counts the Alethe extensions at the evaluation tag. This
script reproduces it from that source:
`python3 scripts/count_replay_effort.py --source <checkout of tacas-ae>` prints
**55 handlers, 256 Handler LoC, 797 Lemma LoC, 1,053 total LoC**. The paper
cites `16d19d7` and reports **56, 263, 797, 1,060**. That revision has an
additional seven-line `bv_bitwise_slicing` registration. Only the Bitvectors row
changes: **13 / 72 / 337 / 409** at the evaluation tag, versus
**14 / 79 / 337 / 416** in the paper. The paper is not modified by this script.

On `tacas-evals` the replay code was reorganized for CPC, and the fences were
rewritten on 2026-12-03. The output then:

| Table | Handlers | Handler LoC | Lemma LoC | Total |
|---|---:|---:|---:|---:|
| Alethe | 61 | 336 | 1,395 | 1,731 |
| CPC | 74 | 528 | 1,393 | 1,921 |
| Counted for both | 53 | 305 | 1,218 | 1,523 |

The Alethe table grew since the tag for three reasons. The bit-blasting steps
are now replayed by reflection (`BitBlast.lean`, `BitBlastRules.lean`: five
handlers and 574 lines of supporting code). A third `assume` handler
covers the array encoding's axioms, with the code that reads array views back.
And a rewrite handler shared with CPC lists the rule under both formats' names,
one more pattern line each.
