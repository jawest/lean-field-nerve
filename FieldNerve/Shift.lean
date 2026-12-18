import FieldNerve.Internal.DgShiftComposition
import FieldNerve.Internal.MappingSSet

/-!
# Signed shift on the actual simplicial mapping modules

Use the degreewise dg shift before good truncation and inverse Dold–Kan.
The normalized n-coordinate has sign (-1)^(a*(-n)). Composition in the
module tensor has the later arrow first. The enriched functor uses the
usual cartesian order, with the earlier arrow first.
-/

open CategoryTheory CategoryTheory.Category CochainComplex.HomComplex
open ComplexShape (embeddingDownNat down)
open Simplicial Opposite AlgebraicTopology
open GLCFoundations GLCFoundations.AlexanderWhitney GLCFoundations.TruncatedHom
open scoped TensorProduct
set_option warningAsError true

noncomputable section
universe u

namespace FieldNerve

/-- Unbounded cochain complexes of vector spaces in the universe of k. -/
abbrev Ch (k : Type u) [Field k] := CochainComplex (ModuleCat.{u} k) ℤ

variable {k : Type u} [Field k] (a : ℤ) (E F G : Ch k)

theorem read_natural {K L : Ch k} (f : K ⟶ L) (n : ℕ) :
    (HomologicalComplex.truncLE'Map f embeddingDownNat).f n ≫ read L n =
      read K n ≫ f.f (-(n : ℤ)) := by
  cases n with
  | zero =>
    have b : embeddingDownNat.BoundaryLE 0 :=
      embeddingDownNat.boundaryLE (j := 0) (k' := 1) (by decide)
        (by intro i; change -(i : ℤ) ≠ 1; omega)
    rw [HomologicalComplex.truncLE'Map_f_eq_cyclesMap f embeddingDownNat b (i' := 0) rfl]
    change (_ ≫ _ ≫ (L.truncLE'XIsoCycles embeddingDownNat (i' := 0) rfl b).inv) ≫
      (L.truncLE'XIsoCycles embeddingDownNat (i' := 0) rfl b).hom ≫ L.iCycles 0 = _
    rw [assoc, assoc, Iso.inv_hom_id_assoc, HomologicalComplex.cyclesMap_i]
    rfl
  | succ i =>
    have b := embeddingDownNat.not_boundaryLE_prev (show (down ℕ).Rel (i+1) i from rfl)
    rw [HomologicalComplex.truncLE'Map_f_eq f embeddingDownNat b rfl]
    change (_ ≫ _ ≫ (atSucc L i).inv) ≫ (atSucc L i).hom = _
    rw [assoc, assoc, Iso.inv_hom_id, comp_id]
    rfl

/-- Shift both arguments with the signed cochain map in every degree. -/
def shiftMap : mappingModule k E F ⟶ mappingModule k (E⟦a⟧) (F⟦a⟧) :=
  Abelian.DoldKan.Γ.map (HomologicalComplex.truncLE'Map (dgShiftHomMap k E F a) embeddingDownNat)

/-- Every signed shift is invertible on the full simplicial Hom object. -/
theorem shiftMap_isIso : IsIso (shiftMap a E F) := by
  letI := dgShiftHomMap_isIso k E F a
  let T := embeddingDownNat.truncLE'Functor (ModuleCat.{u} k)
  change IsIso (Abelian.DoldKan.Γ.map (T.map (dgShiftHomMap k E F a)))
  infer_instance

theorem shift_read (n : ℕ) :
    (shiftMap a E F).app (op ⦋n⦌) ≫ simplexRead k (E⟦a⟧) (F⟦a⟧) n =
      simplexRead k E F n ≫ (dgShiftHomMap k E F a).f (-(n : ℤ)) := by
  let f := HomologicalComplex.truncLE'Map (dgShiftHomMap k E F a) embeddingDownNat
  have e : (normalizedMooreComplex _).map (shiftMap a E F) ≫
      (mappingChainIso k (E⟦a⟧) (F⟦a⟧)).hom = (mappingChainIso k E F).hom ≫ f :=
    (normalizationAdjunction k).counit.naturality f
  have h := HomologicalComplex.congr_hom e n
  simp only [HomologicalComplex.comp_f] at h
  rw [simplexRead, simplexRead, ← assoc, project_naturality, assoc, reassoc_of% h]
  unfold f
  erw [read_natural (dgShiftHomMap k E F a)]
  simp only [Category.assoc]

abbrev shiftAt {n : ℕ} (x : (mappingModule k E F) _⦋n⦌) :=
  ((shiftMap a E F).app (op ⦋n⦌)).hom x

theorem read_shiftAt {n : ℕ} (x : (mappingModule k E F) _⦋n⦌) :
    (simplexRead k (E⟦a⟧) (F⟦a⟧) n).hom (shiftAt a E F x) =
      ((dgShiftHomMap k E F a).f (-(n : ℤ))).hom ((simplexRead k E F n).hom x) :=
  congrArg (fun f => ModuleCat.Hom.hom f x) (shift_read a E F n)

theorem shift_vertex (x : (mappingModule k E F) _⦋0⦌) :
    vertexHomEquiv k (E⟦a⟧) (F⟦a⟧) (shiftAt a E F x) =
      (shiftFunctor (Ch k) a).map (vertexHomEquiv k E F x) := by
  apply Cochain.ofHom_injective
  rw [← simplexRead_vertex, read_shiftAt, simplexRead_vertex]
  exact dgShiftHomMap_ofHom k a _

theorem shift_natural {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : (mappingModule k E F) _⦋n⦌) :
    ((mappingModule k (E⟦a⟧) (F⟦a⟧)).map θ.op).hom (shiftAt a E F x) =
      shiftAt a E F (((mappingModule k E F).map θ.op).hom x) :=
  congrArg (fun f => ModuleCat.Hom.hom f x) ((shiftMap a E F).naturality θ.op).symm

theorem shift_identity (n : ℕ) :
    shiftAt a E E (identitySimplex k E n) = identitySimplex k (E⟦a⟧) n := by
  unfold identitySimplex
  rw [← shift_natural]
  congr 1
  apply (vertexHomEquiv k (E⟦a⟧) (E⟦a⟧)).injective
  rw [shift_vertex, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    CategoryTheory.Functor.map_id]


/-- Signed simultaneous shift commutes with every Alexander–Whitney cut. -/
theorem shift_product :
    simplicialComp k E F G ≫ shiftMap a E G =
      pointwiseMap _ _ (shiftMap a F G) (shiftMap a E F) ≫
        simplicialComp k (E⟦a⟧) (F⟦a⟧) (G⟦a⟧) := by
  apply simplexRead_ext
  intro n
  change ∀ x : (mappingModule k F G) _⦋n⦌ ⊗[k] (mappingModule k E F) _⦋n⦌, _
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul g f =>
    change (simplexRead k (E⟦a⟧) (G⟦a⟧) n).hom
      (shiftAt a E G (composeSimplex k E F G g f)) =
      (simplexRead k (E⟦a⟧) (G⟦a⟧) n).hom (composeSimplex k (E⟦a⟧) (F⟦a⟧) (G⟦a⟧)
        (shiftAt a F G g) (shiftAt a E F f))
    rw [read_shiftAt, composeSimplex_read, composeSimplex_read, sumCuts, sumCuts, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [shift_natural, shift_natural, read_shiftAt, read_shiftAt]
    exact (cochainDgShift (A := ModuleCat.{u} k) k a).map_comp
      (x := E) (y := F) (z := G)
      (show -((n - i.val : ℕ) : ℤ) + -(i.val : ℤ) = -(n : ℤ) by omega) _ _

private theorem eval_product {U V W U' V' W' : SimplicialObject (ModuleCat.{u} k)}
    (c : pointwise U V ⟶ W) (d : pointwise U' V' ⟶ W')
    (i : U ⟶ U') (j : V ⟶ V') (r : W ⟶ W') (h : c ≫ r = pointwiseMap U V i j ≫ d)
    {n : ℕ} (x : U _⦋n⦌) (y : V _⦋n⦌) :
    (r.app (op ⦋n⦌)).hom ((c.app (op ⦋n⦌)).hom (x ⊗ₜ[k] y)) =
      (d.app (op ⦋n⦌)).hom ((i.app (op ⦋n⦌)).hom x ⊗ₜ[k] (j.app (op ⦋n⦌)).hom y) :=
  congrArg (fun m => ModuleCat.Hom.hom m (x ⊗ₜ[k] y)) (NatTrans.congr_app h (op ⦋n⦌))

theorem shift_compose {n : ℕ} (g : (mappingModule k F G) _⦋n⦌)
    (f : (mappingModule k E F) _⦋n⦌) :
    shiftAt a E G (composeSimplex k E F G g f) =
      composeSimplex k (E⟦a⟧) (F⟦a⟧) (G⟦a⟧) (shiftAt a F G g) (shiftAt a E F f) :=
  eval_product _ _ _ _ _ (shift_product a E F G) g f

variable (k)

local instance : SimplicialCategory (Ch k) := mappingSimplicialCategory k

/-- The signed dg shift as a simplicially enriched endofunctor. -/
def enrichedShift : EnrichedFunctor SSet.{u} (Ch k) (Ch k) where
  obj X := X⟦a⟧
  map X Y := (SimplicialModule.forgetToSSet k).map (shiftMap a X Y)
  map_id X := by
    apply NatTrans.ext
    funext t i
    change shiftAt a X X (((mappingSSetEnrichment k).id X).app (op ⦋t.unop.len⦌) PUnit.unit) =
      ((mappingSSetEnrichment k).id (X⟦a⟧)).app (op ⦋t.unop.len⦌) PUnit.unit
    rw [mappingSSetEnrichment_id, mappingSSetEnrichment_id, shift_identity]
  map_comp X Y Z := by
    apply NatTrans.ext
    funext t x
    let f : (mappingModule k X Y) _⦋t.unop.len⦌ := x.1
    let g : (mappingModule k Y Z) _⦋t.unop.len⦌ := x.2
    exact (congrArg (shiftAt a X Z) (mappingSSetEnrichment_comp k X Y Z f g)).trans
      ((shift_compose a X Y Z g f).trans
        (mappingSSetEnrichment_comp k (X⟦a⟧) (Y⟦a⟧) (Z⟦a⟧)
          (shiftAt a X Y f) (shiftAt a Y Z g)).symm)

/-- Postcompose the enriched functor representing each coherent simplex. -/
def nerveShift :
    mappingNerve (A := ModuleCat.{u} k) k ⟶ mappingNerve (A := ModuleCat.{u} k) k where
  app _ x := EnrichedFunctor.comp SSet x (enrichedShift k a)
  naturality _ _ _ := rfl

theorem nerveShift_vertex (x : (mappingNerve (A := ModuleCat.{u} k) k) _⦋0⦌) :
    mappingNerveVertices k ((nerveShift k a).app _ x) = (mappingNerveVertices k x)⟦a⟧ := rfl

end FieldNerve
