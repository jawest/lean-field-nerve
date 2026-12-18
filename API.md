# Supported API

Use `import FieldNerve`. Keep the field explicit when choosing the local instance with `letI := FieldNerve.category k`. For `k : Type u`, the complexes have terms in `ModuleCat.{u} k`, mapping spaces live in `SSet.{u}`, and the nerve lives in `SSet.{u+1}`. There is no boundedness, finite-dimensionality or characteristic assumption.

## FieldNerve namespace

| Declarations | Content |
| --- | --- |
| `Ch k`, `dg k`, `homComplex E F` | Objects, dg data and scalar-linear mapping complex. |
| `maps E F`, `space E F`, `kan E F` | Simplicial module, its underlying simplicial set and Kan proof. |
| `normalize E F n` | Normalized homology in degree n is isomorphic to Hom cohomology in degree −n. |
| `unit E n`, `compose f g`, `compose_eq` | Identity simplex and composition, identified with Mathlib's cartesian simplicial composition. The earlier map f goes first. |
| `unit_compose`, `compose_unit`, `compose_assoc` | Both identity laws and associativity for arbitrary n-simplices. |
| `category k`, `nerve k`, `vertices k`, `quasicategory k`, `homotopyCategory k` | Mathlib simplicial category, coherent nerve, vertex equivalence, inner horn fillers and equivalence with the chain homotopy category. |
| `shiftMap a E F`, `shiftMap_isIso`, `shiftAt a E F x` | Simultaneous signed shift on mapping modules, invertibility, and evaluation on a simplex. |
| `shift_read`, `read_shiftAt`, `shift_vertex`, `shift_natural` | Compatibility with normalized coordinates, ordinary shifted chain maps, faces and degeneracies. |
| `shift_identity`, `shift_product`, `shift_compose a E F G g f` | Compatibility with identity simplices, the actual tensor composition morphism, and evaluation on the pair (g,f) in tensor order. |
| `enrichedShift k a`, `nerveShift k a`, `nerveShift_vertex` | Enriched endofunctor, induced map of simplicial sets, and its action on objects. |

## Lower-level results

The following retained names live in `GLCFoundations`. Their proofs are part of the same package. All other implementation names and `FieldNerve.Internal` import paths are outside the supported API.

| Layer | Declarations |
| --- | --- |
| Cochains | `linearHomComplex`, `mappingBifunctor`, `cochainDgModel`, `dgCochainComp`, `dgCochainComp_ofHom` |
| Signed shifts | `linearHomSourceShiftIso`, `linearHomTargetShiftIso`, `cochainDgShift`, `dgShiftHomMap_apply`, `dgShiftHomMap_ofHom`, `dgShiftHomMap_isIso` |
| Shift coherences at dg level | `dgShiftAddIso_naturality`, `dgShiftAddIso_inv_naturality`, `dgShiftZeroIso_naturality`, `dgShiftAddIso_assoc`, `dgShiftAddIso_zero_add`, `dgShiftAddIso_add_zero` |
| Normalization | `mappingChains`, `simplicialMapping`, `simplicialMappingNormalization`, `mappingChainsComp`, `mappingChainsComp_tmul`, `mappingChainsComp_assoc` |
| Simplicial composition | `simplicialComp`, `simplicialId`, `simplicialComp_leftId`, `simplicialComp_rightId`, `simplicialComp_assoc`, `simplexRead`, `composeSimplex_read`, `composeSimplex_vertex`, `cochainEdge`, `simplexRead_cochainEdge` |
| Enrichment | `mappingEnrichment`, `mappingSSetEnrichment`, `mappingSimplicialCategory`, `mappingUnitEquiv_comp`, `mappingUnitEquiv_id`, `vertexHomEquiv`, `homotopy_iff_mappingEdge` |
| Nerve | `simplicialNerve_quasicategory`, `mappingNerve_quasicategory`, `mappingHoEquivalence`, `mappingGen_eq_iff` |

## Conventions

For f of degree p followed by g of degree q the differential is
`d(g ∘ f) = d(g) ∘ f + (-1)^q g ∘ d(f)`.
The dg composition accepts f then g. The tensor map `simplicialComp` accepts g then f so that the tensor differential has this sign. The cartesian simplicial category swaps the factors back. The tests evaluate the resulting mixed cut on scalars 2 and 3 and get 6.

A shift a multiplies a degree r cochain by `(-1)^(a*r)` after reindexing. On the normalized n-coordinate, r is −n. At n = 0 good truncation retains cycles. An edge is tested at a = −1 with a nonzero normalized coefficient. The shift addition and zero isomorphisms above are dg laws. A higher coherent action of the group of integers on the nerve is outside this API.

The kernel audit covers the whole library, including private proof dependencies. The public nerve result applies to the given coherent nerve, and the general inner-horn theorem takes an already simplicially enriched, locally Kan category as input. The comparison on homotopy categories is an ordinary categorical equivalence.
