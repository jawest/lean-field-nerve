# FieldNerve

A standalone Lean 4.19 library for the homotopy coherent nerve of unbounded cochain complexes of vector spaces over a field. The objects are actual complexes. A vertex of the mapping space is an ordinary chain map. The construction retains higher simplices, composes them and fills every inner horn of the nerve.

Licensed under [Apache 2.0](LICENSE). See [provenance](PROVENANCE.md) for the precise extraction and dependency notices.

## Quick start

With the pinned toolchain available through elan, run the following from this directory.

```sh
lake exe cache get
sh check.sh
```

The cache command is optional when Mathlib oleans are already available. The check builds the library, audits its safe kernel declarations, runs the rational examples, and builds the separate [client](downstream/Client.lean). It uses Python 3 with the standard library. The client has its own Lake manifest. To reuse the parent's downloaded dependencies on Unix, create `downstream/.lake` and link `downstream/.lake/packages` to `../../.lake/packages` before checking.

A consuming project can use the same relative-path dependency as the client. For a sibling directory named `FieldNerve`, add this to its `lakefile.toml`.

```toml
[[require]]
name = "FieldNerve"
path = "../FieldNerve"
```

Then import just the public module.

```lean
import FieldNerve

open CategoryTheory FieldNerve
universe u
variable (k : Type u) [Field k]

example : SSet.Quasicategory (FieldNerve.nerve k) := quasicategory k
example (E F : Ch k) : SSet.KanComplex (space E F) := kan E F
```

## What is verified

* The scalar-linear Hom complex has closed units, bilinear associative composition and the graded Leibniz law. Simultaneous shift by an integer acts with the Koszul sign, including on nonclosed cochains.
* Good truncation at zero followed by inverse Dold–Kan gives simplicial modules. An Alexander–Whitney comparison supplies the tensorator. The two unit equations and associativity hold for the actual morphisms.
* Forgetting to simplicial sets gives a Mathlib simplicial category. Its mapping spaces are Kan. Its coherent nerve is a quasicategory, with homotopy category equivalent to the ordinary chain homotopy category.
* The signed shift induces an isomorphism of the individual simplicial mapping modules. It respects composition in every dimension and units. It defines a simplicially enriched endofunctor and an endomorphism of the coherent nerve.

See [verification results](VERIFICATION.md) for the exact checks and [API](API.md) for order conventions, public declarations and the scope of these comparisons. The supported model is field complexes. There is no general dg-category-to-nerve construction, stability theorem, filtered colimit theorem or geometric input in this release.
