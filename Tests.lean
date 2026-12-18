import FieldNerve
open CategoryTheory
set_option warningAsError true

section MappingChainsCompSmoke
open GLCFoundations GLCFoundations.AlexanderWhitney CochainComplex.HomComplex ComplexShape
open scoped TensorProduct

-- E is the identity disk in degrees 0 and 1. The earlier arrow f sends
-- E¹ to ℚ in degree 0. The later arrow g is the closed degree −1 witness.
-- The (1,1) tensor boundary therefore evaluates to −1 on the generator.
example :
    let V := ModuleCat.of ℚ ℚ
    let h : (up ℤ).Rel 0 1 := by decide
    let E := HomologicalComplex.double (𝟙 V) h
    let F := singleAt V 0
    let G := singleAt V (-1)
    let e₀ := HomologicalComplex.doubleXIso₀ (𝟙 V) h
    let e₁ := HomologicalComplex.doubleXIso₁ (𝟙 V) h (by decide)
    let s := HomologicalComplex.singleObjXSelf (up ℤ) 0 V
    let t := HomologicalComplex.singleObjXSelf (up ℤ) (-1) V
    let f : Cochain E F (-1) := Cochain.mk fun i j _ =>
      if hi : i = 1 then
        if hj : j = 0 then eqToHom (congrArg E.X hi) ≫ e₁.hom ≫ s.inv ≫
          eqToHom (congrArg F.X hj.symm)
        else 0
      else 0
    let g := witness V
    let K := mappingChainObj ℚ F G
    let L := mappingChainObj ℚ E F
    let lift := totalTensorMap (mappingChainIso ℚ F G).inv (mappingChainIso ℚ E F).inv
    let prod := lift ≫ normalizedMappingComp ℚ E F G ≫ (mappingChainIso ℚ E G).hom
    let v : Cochain E G (-1) :=
      (summand K L (show 1 + 1 = 2 from rfl) ≫ (totalTensor K L).d 2 1 ≫
        prod.f 1 ≫ TruncatedHom.read (linearHomComplex ℚ E G) 1).hom
          (mappingOne ℚ F G g ⊗ₜ[ℚ] mappingOne ℚ E F f)
    (e₀.inv ≫ v.v 0 (-1) (by decide) ≫ t.hom).hom (1 : ℚ) = -1 := by
  intro V h E F G e₀ e₁ s t f g K L lift prod v
  unfold v prod lift K L
  rw [normalizedMappingComp_compare]
  erw [mappingChainsComp_boundary ℚ E F G g f]
  rw [δ_v _ _ (by decide) _ 0 (-1) _ (-2) 1 (by decide) (by decide),
    Cochain.comp_v f g _ 1 0 (-1) (by decide) (by decide)]
  have hg : g.v 0 (-1) (by decide) = s.hom ≫ t.inv := by
    simp only [g, witness, Cochain.mk_v, dite_true]
    rfl
  have hf : f.v 1 0 (by decide) = e₁.hom ≫ s.inv := by
    simp only [f, Cochain.mk_v, dite_true, eqToHom_refl, Category.id_comp, Category.comp_id]
  have hd : E.d 0 1 = e₀.hom ≫ 𝟙 V ≫ e₁.inv :=
    HomologicalComplex.double_d (𝟙 V) h (by decide)
  have hz : G.d (-2) (-1) = 0 := HomologicalComplex.single_obj_d _ _ _ _ _
  rw [hg, hf, hd, hz, Limits.comp_zero, zero_add, Int.negOnePow_neg, Int.negOnePow_one,
    Units.neg_smul, one_smul]
  simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.id_comp, Category.comp_id]
  rfl

end MappingChainsCompSmoke

section MappingSimplicialCompSmoke
open GLCFoundations CochainComplex.HomComplex ComplexShape

-- Two cochains between consecutive shifts of ℚ. Compose their actual
-- degeneracies, then evaluate the normalized two-simplex on the generator.
example :
    let V := ModuleCat.of ℚ ℚ
    let E := singleAt V 0
    let F := singleAt V (-1)
    let G := singleAt V (-2)
    let g : Cochain F G (-1) := Cochain.mk fun i j _ =>
      if hi : i = -1 then
        if hj : j = -2 then
          (HomologicalComplex.singleObjXIsoOfEq (up ℤ) (-1) V i hi).hom ≫
            (HomologicalComplex.singleObjXIsoOfEq (up ℤ) (-2) V j hj).inv
        else 0
      else 0
    let t := composeSimplex ℚ E F G
      (((mappingModule ℚ F G).σ 1).hom (cochainEdge ℚ F G g))
      (((mappingModule ℚ E F).σ 0).hom (cochainEdge ℚ E F (witness V)))
    let v : Cochain E G (-2) := (simplexRead ℚ E G 2).hom t
    ((HomologicalComplex.singleObjXIsoOfEq (up ℤ) 0 V 0 rfl).inv ≫
      v.v 0 (-2) (by decide) ≫
      (HomologicalComplex.singleObjXIsoOfEq (up ℤ) (-2) V (-2) rfl).hom).hom (1 : ℚ) = 1 := by
  intro V E F G g t v
  unfold v t
  rw [composeSimplex_mixed, simplexRead_cochainEdge, simplexRead_cochainEdge,
    Cochain.comp_v (witness V) g _ 0 (-1) (-2) (by decide) (by decide)]
  simp only [g, witness, Cochain.mk_v, dite_true, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]
  rfl

end MappingSimplicialCompSmoke

section MappingSimplicialAssocSmoke
open GLCFoundations CochainComplex.HomComplex ComplexShape

-- Three degree −1 maps between consecutive shifts of ℚ. Start with
-- the left bracketing, then use associativity and the (1,2) and (1,1)
-- cuts to read the normalized degree-three coefficient.
example :
    let V := ModuleCat.of ℚ ℚ
    let E := singleAt V 0
    let F := singleAt V (-1)
    let G := singleAt V (-2)
    let H := singleAt V (-3)
    let a (p q : ℤ) : Cochain (singleAt V p) (singleAt V q) (-1) :=
      Cochain.mk fun i j _ =>
        if hi : i = p then
          if hj : j = q then
            (HomologicalComplex.singleObjXIsoOfEq (up ℤ) p V i hi).hom ≫
              (HomologicalComplex.singleObjXIsoOfEq (up ℤ) q V j hj).inv
          else 0
        else 0
    let f := cochainEdge ℚ E F (a 0 (-1))
    let g := cochainEdge ℚ F G (a (-1) (-2))
    let h := cochainEdge ℚ G H (a (-2) (-3))
    let x := ((mappingModule ℚ E F).σ 0).hom (((mappingModule ℚ E F).σ 0).hom f)
    let y := ((mappingModule ℚ F G).σ 0).hom (((mappingModule ℚ F G).σ 1).hom g)
    let z := ((mappingModule ℚ G H).σ 2).hom (((mappingModule ℚ G H).σ 1).hom h)
    let t := composeSimplex ℚ E F H (composeSimplex ℚ F G H z y) x
    let v : Cochain E H (-3) := (simplexRead ℚ E H 3).hom t
    ((HomologicalComplex.singleObjXIsoOfEq (up ℤ) 0 V 0 rfl).inv ≫
      v.v 0 (-3) (by decide) ≫
      (HomologicalComplex.singleObjXIsoOfEq (up ℤ) (-3) V (-3) rfl).hom).hom (1 : ℚ) = 1 := by
  intro V E F G H a f g h x y z t v
  unfold v t x y z f g h
  rw [composeSimplex_assoc, composeSimplex_σ, composeSimplex_edgeTriangle,
    composeSimplex_mixed, simplexRead_cochainEdge, simplexRead_cochainEdge, simplexRead_cochainEdge]
  erw [Cochain.comp_v _ (a (-2) (-3)) _ 0 (-2) (-3) (by decide) (by decide),
    Cochain.comp_v (a 0 (-1)) (a (-1) (-2)) _ 0 (-1) (-2) (by decide) (by decide)]
  simp only [a, Cochain.mk_v, dite_true, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]
  rfl

end MappingSimplicialAssocSmoke

noncomputable section MappingSSetSmoke
open GLCFoundations CochainComplex.HomComplex ComplexShape Simplicial

local instance : SimplicialCategory (CochainComplex (ModuleCat.{0} ℚ) ℤ) :=
  mappingSimplicialCategory ℚ

example (E F : CochainComplex (ModuleCat.{0} ℚ) ℤ) :
    SSet.KanComplex (SimplicialCategory.sHom E F) :=
  mappingSimplicialCategory_kan ℚ E F

example (E : CochainComplex (ModuleCat.{0} ℚ) ℤ) :
    (mappingNerveVertices ℚ) ((mappingNerveVertices ℚ).symm E) = E :=
  (mappingNerveVertices ℚ).apply_symm_apply E

-- Compose two actual simplices in the cartesian product, in earlier-arrow-first
-- order. The mixed cut of the result sends the generator to 6.
example :
    let V := ModuleCat.of ℚ ℚ
    let E := singleAt V 0
    let F := singleAt V (-1)
    let G := singleAt V (-2)
    let g : Cochain F G (-1) := Cochain.mk fun i j _ =>
      if hi : i = -1 then
        if hj : j = -2 then
          (HomologicalComplex.singleObjXIsoOfEq (up ℤ) (-1) V i hi).hom ≫
            (HomologicalComplex.singleObjXIsoOfEq (up ℤ) (-2) V j hj).inv
        else 0
      else 0
    let x := ((mappingModule ℚ E F).σ 0).hom (cochainEdge ℚ E F ((2 : ℚ) • witness V))
    let y := ((mappingModule ℚ F G).σ 1).hom (cochainEdge ℚ F G ((3 : ℚ) • g))
    let t := (SimplicialCategory.sHomComp E F G).app (Opposite.op ⦋2⦌) (x, y)
    let v : Cochain E G (-2) := (simplexRead ℚ E G 2).hom t
    ((HomologicalComplex.singleObjXIsoOfEq (up ℤ) 0 V 0 rfl).inv ≫
      v.v 0 (-2) (by decide) ≫
      (HomologicalComplex.singleObjXIsoOfEq (up ℤ) (-2) V (-2) rfl).hom).hom (1 : ℚ) = 6 := by
  intro V E F G g x y t v
  unfold v t x y
  erw [mappingSSetEnrichment_comp ℚ E F G]
  rw [composeSimplex_mixed, simplexRead_cochainEdge, simplexRead_cochainEdge,
    Cochain.smul_comp, Cochain.comp_smul, Cochain.smul_v, Cochain.smul_v,
    Linear.smul_comp, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul,
    Cochain.comp_v (witness V) g _ 0 (-1) (-2) (by decide) (by decide)]
  simp only [g, witness, Cochain.mk_v, dite_true, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]
  change (2 : ℚ) * (3 * 1) = 6
  norm_num

end MappingSSetSmoke
open GLCFoundations CochainComplex.HomComplex in
example :
    let K : CochainComplex (ModuleCat ℚ) ℤ := zeroDifferentialComplex (fun _ => ModuleCat.of ℚ ℚ)
    ((((linearHomSourceShiftIso ℚ K K 1).hom.f 1).hom
      (Cochain.ofHom (𝟙 K))).v (-1) 0 (by decide)).hom (Rat.ofInt 1) = Rat.ofInt (-1) := by
  intro K
  rw [linearHomSourceShiftIso_one_id_component]
  change (-(LinearMap.id : ℚ →ₗ[ℚ] ℚ)) (Rat.ofInt 1) = Rat.ofInt (-1)
  rfl

open GLCFoundations CochainComplex.HomComplex in
example :
    let K : CochainComplex (ModuleCat ℚ) ℤ := zeroDifferentialComplex (fun _ => ModuleCat.of ℚ ℚ)
    let z : Cochain K K 1 := Cochain.mk (fun _ _ _ => 𝟙 (ModuleCat.of ℚ ℚ))
    ((((dgShiftHomMap ℚ K K 1).f 1).hom z).v 0 1 (by decide)).hom (Rat.ofInt 1) =
      Rat.ofInt (-1) := by
  intro K z
  rw [dgShiftHomMap_apply, Cochain.units_smul_v, Cochain.shift_v']
  dsimp only [z]
  rw [Cochain.mk_v, one_mul, Int.negOnePow_one, Units.neg_smul, one_smul]
  change (-(LinearMap.id : ℚ →ₗ[ℚ] ℚ)) (Rat.ofInt 1) = Rat.ofInt (-1)
  rfl

open GLCFoundations CochainComplex.HomComplex in
example :
    let K : CochainComplex (ModuleCat ℚ) ℤ := zeroDifferentialComplex (fun _ => ModuleCat.of ℚ ℚ)
    let z : Cochain K K 1 := Cochain.mk (fun _ _ _ => 𝟙 (ModuleCat.of ℚ ℚ))
    ((((dgShiftHomMap ℚ (K⟦(1 : ℤ)⟧) (K⟦(1 : ℤ)⟧) 1).f 1).hom
      (((dgShiftHomMap ℚ K K 1).f 1).hom z)).v 0 1 (by decide)).hom (Rat.ofInt 1) =
      Rat.ofInt 1 := by
  intro K z
  simp only [dgShiftHomMap_apply, Cochain.shift_units_smul, smul_smul, Int.units_mul_self,
    one_smul, Cochain.shift_v']
  dsimp only [z]
  rw [Cochain.mk_v]
  rfl

section SignedEdge
open GLCFoundations CochainComplex.HomComplex FieldNerve

-- Shift a genuine simplicial edge by −1. The top cochain has degree −1,
-- so the product in the sign exponent is +1.
example :
    let K : Ch ℚ := zeroDifferentialComplex (fun _ => ModuleCat.of ℚ ℚ)
    let z : Cochain K K (-1) := Cochain.mk (fun _ _ _ => 𝟙 (ModuleCat.of ℚ ℚ))
    let t := shiftAt (-1) K K (cochainEdge ℚ K K z)
    let c : Cochain (K⟦(-1 : ℤ)⟧) (K⟦(-1 : ℤ)⟧) (-1) :=
      (simplexRead ℚ _ _ 1).hom t
    (c.v 1 0 (by decide)).hom (Rat.ofInt 1) = Rat.ofInt (-1) := by
  intro K z t c
  unfold c t
  rw [read_shiftAt, simplexRead_cochainEdge, dgShiftHomMap_apply,
    Cochain.units_smul_v, Cochain.shift_v']
  dsimp only [z]
  rw [Cochain.mk_v, show (-1 : ℤ) * -(↑(1 : ℕ) : ℤ) = 1 by decide,
    Int.negOnePow_one, Units.neg_smul, one_smul]
  change (-(LinearMap.id : ℚ →ₗ[ℚ] ℚ)) (Rat.ofInt 1) = Rat.ofInt (-1)
  rfl

example (K L : Ch ℚ) (a : ℤ) : IsIso (shiftMap a K L) :=
  shiftMap_isIso a K L

example : normalizedFieldMappingClass ℚ ≠ 0 := normalizedFieldMappingClass_ne_zero ℚ
end SignedEdge
