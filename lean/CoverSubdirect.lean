import CoverPath

/-!
Subdirectness uses the loops based at 1. A single loop realizes each desired
value, since the colours on every bundle are a permutation of the model group.
-/

namespace FiniteCover

universe u v

def Subdirect (B : Type u) (A : Type v) [Group B] [Group A] : Prop :=
  ∃ (J : Type (max u v)) (_ : Finite J) (p : J → B →* A),
    (∀ j, Function.Surjective (p j)) ∧ Function.Injective (fun b j => p j b)

namespace Cover

variable {W : Type u} {A : Type v} [Group W] [Group A] [Finite W] [Finite A]

def loopValue (c : Coloring W A) : (endpoint W A).ker →* A where
  toFun x := x.val.gain c
  map_one' := rfl
  map_mul' x y := by
    have hx : x.val.tip = 1 := x.property
    change (x.val * y.val).gain c = x.val.gain c * y.val.gain c
    rw [gain_mul, hx, shift_one]

theorem loop_onto (c : Coloring W A) : Function.Surjective (loopValue c) := by
  intro a
  exact ⟨⟨edge 1 ((c 1 1).symm a), rfl⟩, (c 1 1).apply_symm_apply a⟩

theorem loop_separates :
    Function.Injective (fun (x : (endpoint W A).ker) (c : Coloring W A) => loopValue c x) := by
  intro x y h
  have hx : x.val.tip = 1 := x.property
  have hy : y.val.tip = 1 := y.property
  exact Subtype.ext (ext (hx.trans hy.symm) (congrFun h))

theorem subdirect : Subdirect (endpoint W A).ker A := by
  classical
  letI := Fintype.ofFinite W
  letI := Fintype.ofFinite A
  exact ⟨Coloring W A, inferInstance, loopValue, loop_onto, loop_separates⟩

end Cover
end FiniteCover

#print axioms FiniteCover.Cover.loop_onto
#print axioms FiniteCover.Cover.loop_separates
#print axioms FiniteCover.Cover.subdirect
