# FieldNerve: DG mapping complexes and coherent nerves in Lean 4

**FieldNerve** is an Apache 2.0 Lean 4 library for the **homotopy coherent nerve of unbounded cochain complexes over a field**. It formalizes differential graded (DG) mapping complexes, simplicial enrichment via Dold–Kan, and Koszul signs for shifts. It uses Mathlib and makes no characteristic or finite-dimensionality assumption.

[Quick start](#quick-start) · [API and sign conventions](API.md) · [Verification](VERIFICATION.md) · [Provenance](PROVENANCE.md)

## Quick start

Use **Lean 4.19.0** (`leanprover/lean4:v4.19.0`). If your project already depends on Mathlib, align it with revision `c44e0c8ee63ca166450922a373c7409c5d26b00b` (v4.19.0). Add the audited 0.1.0 snapshot to your project's `lakefile.toml`:

```toml
[[require]]
name = "FieldNerve"
git = "https://github.com/jawest/lean-field-nerve.git"
rev = "90a66dbf20bbce5776c8ac3145d9770dea236998"
```

Run `lake update`, then `lake build`. In a Lean file:

```lean
import FieldNerve

open CategoryTheory FieldNerve
universe u
variable (k : Type u) [Field k]

example : SSet.Quasicategory (FieldNerve.nerve k) := quasicategory k
example (E F : Ch k) : SSet.KanComplex (space E F) := kan E F
```

See the [standalone Lake client](downstream/Client.lean) for more examples, including signed shifts.

## What Lean checks

| Layer | Result | Start with |
| --- | --- | --- |
| DG mapping complexes | Scalar-linear Hom, closed units, bilinear associative composition, and the graded Leibniz rule | `FieldNerve.homComplex` |
| Simplicial enrichment | Good truncation and inverse Dold–Kan give simplicial modules. The ordered Alexander–Whitney composition is unital and associative. | `FieldNerve.maps`, `FieldNerve.compose` |
| Homotopy coherent nerve | Mapping spaces are Kan, the nerve is a quasicategory, and its homotopy category is equivalent to the ordinary chain homotopy category. | `FieldNerve.nerve`, `FieldNerve.homotopyCategory` |
| Signed shifts | The Koszul-signed shift respects units and composition in every simplicial dimension, inducing a map of coherent nerves. | `FieldNerve.enrichedShift`, `FieldNerve.nerveShift` |

The objects are actual cochain complexes and vertices of their mapping spaces are ordinary chain maps. This is a concrete field-complex model, **not** a general DG nerve construction or a stability theorem. It does not cover arbitrary coefficient rings, filtered colimits, or the geometric Langlands equivalence. It was extracted from the [Geometric Langlands Lean project](https://github.com/jawest/geometric-langlands-lean) so the homological algebra can be used independently.

## Build and verify this repository

From a checkout, with elan and Python 3 installed:

```sh
lake exe cache get             # optional Mathlib binary cache
sh check.sh
```

The check builds the library, audits its kernel declarations, runs rational regressions, and builds a separate Lake client. To share downloaded dependencies between the checkout and its bundled client on Unix, create `downstream/.lake` and link `downstream/.lake/packages` to `../../.lake/packages` before running the check.

If the optional Mathlib cache is unavailable, skip it and build from the pinned sources. If a fresh consumer needs to run `lake update` without fetching that cache, use `MATHLIB_NO_CACHE_ON_UPDATE=1 lake update`. A cold source build can take significantly longer.

For reuse, pin the [0.1.0 snapshot](https://github.com/jawest/lean-field-nerve/commit/90a66dbf20bbce5776c8ac3145d9770dea236998) and import the public root rather than `FieldNerve.Internal` modules. See the [API](API.md) for stable entry points and the [Apache 2.0 license](LICENSE) for reuse terms.
