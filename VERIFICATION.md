# Candidate verification

## Reproduction

Run `sh check.sh` from the source root. Run `python3 verify.py /path/to/public-checkout` to check the imported bytes against the Git objects. The checkout must contain the exact commit in [PROVENANCE.md](PROVENANCE.md). Git is unnecessary for the ordinary source checks once the external dependencies are installed.

The clean build used Lean 4.19.0 (6caaee842e94), Lake 5.0.0-6caaee8 and the pinned dependency checkouts on x86-64 Linux. It started without package or client build artifacts. Both packages used the same external dependency cache. No monorepo oleans were on the Lean path. A network-only bootstrap of Mathlib was outside this test.

## Checks and controls

| Check | Observed result |
| --- | --- |
| Git source verification | 38 original files matched after reversing the local import relocation. Both regression blocks matched the source revision. |
| Lake root | 40 modules, comprising the 38 imports, the signed shift bridge and the public root. |
| Kernel dependencies | 1,563 safe declarations. The combined transitive axiom set was exactly `propext`, `Classical.choice`, `Quot.sound`. |
| Regression file | 12 examples, including a signed differential of −1, mixed cuts with value 6, a triple cut with value 1, odd shifts and a nonzero normalized degree-one class. |
| Separate consumer | Eight examples in a Lake project with one direct dependency and one import. |
| API inventory | Lean checked 75 documented names and both examples in the README. |
| Negative sign control | Changing the signed edge test to expect +1 failed at the final equality, where the left side was −1. |
| Negative audit control | Deleting `Classical.choice` from the allowlist caused the audit to fail on that axiom. |

[Audit.lean](Audit.lean) uses Lean's kernel-environment axiom collector with one visited set for all safe library declarations, including private helpers. It also prints individual reports for ten central declarations. Unsafe compiler specializations are excluded as roots. Tests, tooling and the downstream client are checked separately from that count. The audit checks dependencies of the compiled terms. The definitions and scope of the stated results still require mathematical review.

The [clean check transcript](CHECK.log) records the standalone entry point. The original monorepo's unrelated checks are outside this standalone run.
