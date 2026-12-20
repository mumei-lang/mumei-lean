# Reading the obligation ID trial

`scripts/expr_translator.py` provides an opt-in `read_obligation_id_poc`
reader for the `obligation_id_poc` object from the canonical contract JSON
report. Pass the object (not the whole report); older reports or reports
without eligible predicates omit the object.

The reader checks the version, validates both tuples and recomputes their
IDs. It returns the entries keyed by path ID. It rejects the whole object
on a reported collision, a repeated path ID, or different query tuples under
one ID. A successful object must have at least one row and no collision
`field`. An identical query at two different paths is valid.

Use the index for comparing declarations and predicate fragments only.
An equal query ID does not establish a rename, logical equivalence, or
proof reuse. Existing dependency and freshness checks still apply, even
when query IDs match. The reader is not called by the bridge, theorem
generation, certificate acceptance or the proof cache.

The test fixture is the `obligation_id_poc` object emitted by
`mumei inspect-contract tests/fixtures/obligation_id_poc.mm --format json`
in the producer repository. It is checked in here so the reader tests can
run without a compiler checkout.
