import FieldNerve.Shift
import FieldNerve.Internal.NerveAssembly

/-!
# FieldNerve

Mapping objects for possibly unbounded cochain complexes of vector spaces.
Use `letI := FieldNerve.category k` locally to use Mathlib simplicial notation.
The public composition below takes the earlier arrow first.
-/

open CategoryTheory Simplicial Opposite GLCFoundations
set_option warningAsError true
noncomputable section
universe u
namespace FieldNerve
variable (k : Type u) [Field k]

abbrev dg := cochainDgModel (A := ModuleCat.{u} k) k
abbrev category : SimplicialCategory (Ch k) := mappingSimplicialCategory k
abbrev nerve : SSet.{u+1} := mappingNerve (A := ModuleCat.{u} k) k

theorem quasicategory : SSet.Quasicategory (nerve k) :=
  mappingNerve_quasicategory (A := ModuleCat.{u} k) k

abbrev vertices : (nerve k) _⦋0⦌ ≃ Ch k := mappingNerveVertices k

abbrev homotopyCategory : SSet.hoFunctor.obj (nerve k) ≌
    HomotopyCategory (ModuleCat.{u} k) (ComplexShape.up ℤ) :=
  mappingHoEquivalence k

variable {k} (E F G : Ch k)

abbrev homComplex := linearHomComplex k E F
abbrev maps := mappingModule k E F
abbrev space := SimplicialModule.underlying (maps E F)

theorem kan : SSet.KanComplex (space E F) := mappingModule_kan k E F

abbrev normalize (n : ℕ) :
    (Abelian.DoldKan.N.obj (maps E F)).homology n ≅ (homComplex E F).homology (-(n : ℤ)) :=
  simplicialMappingHomologyIso k E F n

abbrev unit (n : ℕ) := identitySimplex k E n

variable {E F G} {n : ℕ}

/-- Cartesian argument order. The implementation uses the tensor in the reverse order. -/
abbrev compose (f : (maps E F) _⦋n⦌) (g : (maps F G) _⦋n⦌) :=
  composeSimplex k E F G g f

theorem compose_eq (f : (maps E F) _⦋n⦌) (g : (maps F G) _⦋n⦌) :
    letI := category k
    (SimplicialCategory.sHomComp E F G).app (op ⦋n⦌) (f,g) = compose f g :=
  mappingSSetEnrichment_comp k E F G f g

theorem unit_compose (f : (maps E F) _⦋n⦌) : compose (unit E n) f = f := by
  letI := category k
  have h := congrFun (NatTrans.congr_app (e_id_comp SSet E F) (op ⦋n⦌)) f
  exact (mappingSSetEnrichment_comp k E E F (unit E n) f).symm.trans
    ((congrArg (fun x => ((mappingSSetEnrichment k).comp E E F).app (op ⦋n⦌) (x,f))
      (mappingSSetEnrichment_id k E n).symm).trans h)

theorem compose_unit (f : (maps E F) _⦋n⦌) : compose f (unit F n) = f := by
  letI := category k
  have h := congrFun (NatTrans.congr_app (e_comp_id SSet E F) (op ⦋n⦌)) f
  exact (mappingSSetEnrichment_comp k E F F f (unit F n)).symm.trans
    ((congrArg (fun x => ((mappingSSetEnrichment k).comp E F F).app (op ⦋n⦌) (f,x))
      (mappingSSetEnrichment_id k F n).symm).trans h)

theorem compose_assoc {H : Ch k} (f : (maps E F) _⦋n⦌) (g : (maps F G) _⦋n⦌)
    (h : (maps G H) _⦋n⦌) : compose (compose f g) h = compose f (compose g h) :=
  (composeSimplex_assoc k E F G H h g f).symm

end FieldNerve
