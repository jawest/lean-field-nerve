import FieldNerve

open CategoryTheory Simplicial Opposite FieldNerve
set_option warningAsError true
universe u
variable {k : Type u} [Field k] {E F G H : Ch k} {n : ℕ}

example : SSet.Quasicategory (FieldNerve.nerve k) := quasicategory k

example : SSet.KanComplex (space E F) := kan _ _

example (x : (maps E F) _⦋n⦌) :
    compose (unit E n) x = x ∧ compose x (unit F n) = x :=
  ⟨unit_compose x, compose_unit x⟩

example (x : (maps E F) _⦋n⦌) (y : (maps F G) _⦋n⦌) (z : (maps G H) _⦋n⦌) :
    compose (compose x y) z = compose x (compose y z) := compose_assoc x y z

example (x : (maps E F) _⦋n⦌) (y : (maps F G) _⦋n⦌) (a : ℤ) :
    shiftAt a E G (compose x y) = compose (shiftAt a E F x) (shiftAt a F G y) :=
  shift_compose a E F G y x

example (a : ℤ) (v : (FieldNerve.nerve k) _⦋0⦌) :
    vertices k ((nerveShift k a).app _ v) = (vertices k v)⟦a⟧ :=
  nerveShift_vertex k a v

example (E F : Ch k) (n : ℕ) :
    Nonempty ((Abelian.DoldKan.N.obj (maps E F)).homology n ≅
      (homComplex E F).homology (-(n : ℤ))) := ⟨normalize E F n⟩

example : Nonempty (SSet.hoFunctor.obj (FieldNerve.nerve k) ≌
    HomotopyCategory (ModuleCat.{u} k) (ComplexShape.up ℤ)) := ⟨homotopyCategory k⟩
