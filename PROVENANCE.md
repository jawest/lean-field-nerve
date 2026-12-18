# Provenance and licensing review

## Project source

The source is [jawest/geometric-langlands-lean at eec70cc](https://github.com/jawest/geometric-langlands-lean/tree/eec70cc4219e5fe361e903cd09ef17f7cb06d969). The verified public commit is `eec70cc4219e5fe361e903cd09ef17f7cb06d969`, tree `542430e0b8acc16c39ee919e9e40280333b3e862`. Attribution remains with that project and its contributors. The commit metadata alone does not establish authorship or ownership of each file.

[ORIGINS.tsv](ORIGINS.tsv) gives the paths, SHA-256 digests before and after import relocation, and direct project dependencies. The two source roots are `GLCDgShiftComposition` and `GLCNerveAssembly`. Their exact project-local transitive import closure contains 38 modules and 7,967 source lines. The closure is minimal for these unmodified module bodies and their declared imports. No claim is made about the fewest individual declarations sufficient to reconstruct the proofs.

* Each original `GLCName.lean` became `FieldNerve/Internal/Name.lean`. Only the corresponding import prefixes were replaced. Mathematical namespaces are preserved. Loading the original monorepo modules alongside this extraction can therefore cause duplicate declarations.
* The shift branch includes the field cohomology model, dg H⁰, ordinary localization, mapping invariance and the shift comparisons. The nerve branch includes normalized chains, field examples, Alexander–Whitney, simplicial composition, Kan lifting, the homotopy category comparison and inner horn assembly. No later cone stability, filtered-diagram or geometric modules are imported.
* [Tests.lean](Tests.lean) retains the source [check.sh](https://github.com/jawest/geometric-langlands-lean/blob/eec70cc4219e5fe361e903cd09ef17f7cb06d969/check.sh) blocks at lines 16738–16917 and 26733–26768, followed by new edge and invertibility checks. The new nerve shift uses the elementary postcomposition formula also used upstream (file `GLCSpacesNerve.lean`, declaration `GLCFoundations.Spaces.onNerve`). That file is outside the import closure.
* [FieldNerve/Shift.lean](FieldNerve/Shift.lean), the root façade, tests outside the two blocks, audit, client, verification scripts and documentation are candidate additions. The manifests preserve the original external revisions. The direct Mathlib requirement uses the resolved commit in place of the original tag.

Run `python3 verify.py /path/to/geometric-langlands-lean` to compare the inverse relocation and both test blocks against Git objects at the exact commit. The normal check verifies the closure and both sets of module digests without access to that repository.

## Release decision

The source in this standalone repository is distributed under [Apache License 2.0](LICENSE), as authorized by the project owner. This license does not change the terms of the original monorepo or external dependencies. The original monorepo did not have a repository-wide license at the source commit. Its OpenAI Math notice concerns the separate affine port `GLCAffineReuse.lean`, which is not included here.

## External dependencies

External sources, oleans, caches and toolchains are excluded from this archive. Lean 4.19.0 has an Apache-2.0 root license with separate notices in its distribution. The table records the license files observed in the pinned Git checkouts. Their terms apply to their own sources. See [lake-manifest.json](lake-manifest.json) for URLs and complete resolution metadata.

| Package | Revision | Root license |
| --- | --- | --- |
| mathlib | `c44e0c8ee63ca166450922a373c7409c5d26b00b` | [Apache-2.0](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/LICENSE) |
| plausible | `77e08eddc486491d7b9e470926b3dbe50319451a` | [Apache-2.0](https://github.com/leanprover-community/plausible/blob/77e08eddc486491d7b9e470926b3dbe50319451a/LICENSE) |
| LeanSearchClient | `25078369972d295301f5a1e53c3e5850cf6d9d4c` | [Apache-2.0](https://github.com/leanprover-community/LeanSearchClient/blob/25078369972d295301f5a1e53c3e5850cf6d9d4c/LICENSE) |
| importGraph | `e6a9f0f5ee3ccf7443a0070f92b62f8db12ae82b` | [Apache-2.0](https://github.com/leanprover-community/import-graph/blob/e6a9f0f5ee3ccf7443a0070f92b62f8db12ae82b/LICENSE) |
| proofwidgets | `c4919189477c3221e6a204008998b0d724f49904` | [Apache-2.0](https://github.com/leanprover-community/ProofWidgets4/blob/c4919189477c3221e6a204008998b0d724f49904/LICENSE) |
| aesop | `5d50b08dedd7d69b3d9b3176e0d58a23af228884` | [Apache-2.0](https://github.com/leanprover-community/aesop/blob/5d50b08dedd7d69b3d9b3176e0d58a23af228884/LICENSE) |
| Qq | `fa4f7f15d97591a9cf3aa7724ba371c7fc6dda02` | [Apache-2.0](https://github.com/leanprover-community/quote4/blob/fa4f7f15d97591a9cf3aa7724ba371c7fc6dda02/LICENSE) |
| batteries | `f5d04a9c4973d401c8c92500711518f7c656f034` | [Apache-2.0](https://github.com/leanprover-community/batteries/blob/f5d04a9c4973d401c8c92500711518f7c656f034/LICENSE) |
| Cli | `02dbd02bc00ec4916e99b04b2245b30200e200d0` | [MIT](https://github.com/leanprover/lean4-cli/blob/02dbd02bc00ec4916e99b04b2245b30200e200d0/LICENSE) |
