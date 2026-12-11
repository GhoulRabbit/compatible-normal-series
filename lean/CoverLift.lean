import CoverKernel
import CoverSubdirect

/-!
One finite cover depending only on W and A serves all the input problems at
once. The input index type need not be finite.
-/

namespace FiniteCover
universe u v

variable {I : Type v} {W A : Type u} [Group W] [Group A]
variable {H E : I → Type u} [∀ i, Group (H i)] [∀ i, Group (E i)]

def Joint (f : ∀ i, W →* H i) : Prop :=
  (∀ i, Function.Surjective (f i)) ∧
    ∀ i j, Nonempty ((f i).ker ≃* (f j).ker)

def Compatible (G : I → Type u) [∀ i, Group (G i)] : Prop :=
  ∃ (Z : Type u) (_ : Group Z), Finite Z ∧ ∃ f : ∀ i, Z →* G i, Joint f

/-- Marking a lift records both commutativity and surjectivity onto each
individual fibre product. -/
def Over {Z : Type u} [Group Z] (p : Z →* W) (f : ∀ i, W →* H i)
    (e : ∀ i, E i →* H i) (q : ∀ i, Z →* E i) : Prop :=
  (∀ i x, e i (q i x) = f i (p x)) ∧
    ∀ i w y, f i w = e i y → ∃ x, p x = w ∧ q i x = y

variable [Finite W] [Finite A] [∀ i, Finite (H i)]

theorem lift_fixed (f : ∀ i, W →* H i) (e : ∀ i, E i →* H i)
    (hf : Joint f) (he : ∀ i, Function.Surjective (e i))
    (k : ∀ i, Nonempty (A ≃* (e i).ker)) :
    ∃ q : ∀ i, Cover W A →* E i, Joint q ∧ Over (Cover.endpoint W A) f e q := by
  let d : ∀ i, Frame (f i) (e i) A := fun i =>
    ⟨Section.pick (he i), Classical.choice (k i)⟩
  refine ⟨fun i => (d i).decode, ⟨fun i => (d i).onto (hf.1 i), ?_⟩,
    fun i => (d i).project, fun i => (d i).pair_lift⟩
  intro i j
  let s := Bridge.choose (Section.pick (hf.1 i)) (Section.pick (hf.1 j))
    (Classical.choice (hf.2 i j))
  exact ⟨(d i).kernelEquiv (d j) s⟩

/-- A universal extension is chosen before the group family or any of its
extensions. Its kernel embeds subdirectly into a finite power of A. -/
theorem universal (W A : Type u) [Group W] [Group A] [Finite W] [Finite A] :
    ∃ (Z : Type u) (_ : Group Z), Finite Z ∧ ∃ p : Z →* W,
      Function.Surjective p ∧ Subdirect p.ker A ∧
        ∀ (H E : I → Type u) [∀ i, Group (H i)] [∀ i, Group (E i)]
          [∀ i, Finite (H i)] (f : ∀ i, W →* H i) (e : ∀ i, E i →* H i),
          Joint f → (∀ i, Function.Surjective (e i)) →
          (∀ i, Nonempty (A ≃* (e i).ker)) →
          ∃ q : ∀ i, Z →* E i, Joint q ∧ Over p f e q := by
  refine ⟨Cover W A, inferInstance, inferInstance, Cover.endpoint W A,
    Cover.endpoint_onto, Cover.subdirect, ?_⟩
  intro H E _ _ _ f e hf he k
  exact lift_fixed f e hf he k

omit [Finite W] [Finite A] in
theorem compatible_extension [Nonempty I] [∀ i, Finite (E i)]
    (e : ∀ i, E i →* H i) (he : ∀ i, Function.Surjective (e i))
    (hk : ∀ i j, Nonempty ((e i).ker ≃* (e j).ker)) (h : Compatible H) :
    Compatible E := by
  obtain ⟨Z, inst, hZ, f, hf⟩ := h
  let i₀ := Classical.arbitrary I
  obtain ⟨q, hq, _⟩ := lift_fixed f e hf he (hk i₀)
  exact ⟨Cover Z (e i₀).ker, inferInstance, inferInstance, q, hq⟩

end FiniteCover

#print axioms FiniteCover.lift_fixed
#print axioms FiniteCover.universal
#print axioms FiniteCover.compatible_extension
