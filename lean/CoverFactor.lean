import CoverLift

/-!
The kernel of the natural map G/B → G/C is C/B. Here B ≤ C and both
are normal in the ambient group, as in an ordinary normal series.
-/

namespace FiniteCover

universe u v
variable {G : Type u} [Group G] {B C : Subgroup G} [B.Normal] [C.Normal]

def down (h : B ≤ C) : G ⧸ B →* G ⧸ C :=
  QuotientGroup.map B C (MonoidHom.id G) (fun _ hx => h hx)

theorem down_onto (h : B ≤ C) : Function.Surjective (down h) := by
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact ⟨QuotientGroup.mk g, rfl⟩

def ontoKernel (h : B ≤ C) : C →* (down h).ker :=
  ((QuotientGroup.mk' B).comp C.subtype).codRestrict (down h).ker <| by
    intro x
    exact (QuotientGroup.eq_one_iff (N := C) x.val).mpr x.property

theorem ontoKernel_surjective (h : B ≤ C) : Function.Surjective (ontoKernel h) := by
  rintro ⟨x, hx⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have hC : g ∈ C := (QuotientGroup.eq_one_iff _).mp hx
  exact ⟨⟨g, hC⟩, Subtype.ext rfl⟩

theorem ontoKernel_ker (h : B ≤ C) : B.subgroupOf C = (ontoKernel h).ker := by
  ext x
  rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, Subtype.ext_iff]
  exact (QuotientGroup.eq_one_iff _).symm

noncomputable def quotientFactor (h : B ≤ C) :
    C ⧸ B.subgroupOf C ≃* (down h).ker :=
  (QuotientGroup.quotientMulEquivOfEq (ontoKernel_ker h)).trans
    (QuotientGroup.quotientKerEquivOfSurjective (ontoKernel h) (ontoKernel_surjective h))

section
variable {I : Type v} {D F : I → Type u}
variable [∀ i, Group (D i)] [∀ i, Group (F i)]

theorem trivial_compatible [Nonempty I] [∀ i, Finite (D i)]
    (h : ∀ i (x : D i), x = 1) : Compatible D := by
  let t := Classical.arbitrary I
  let f : ∀ i, D t →* D i := fun _ => 1
  refine ⟨D t, inferInstance, inferInstance, f, ?_, ?_⟩
  · intro i x
    exact ⟨1, (h i x).symm⟩
  · intro i j
    refine ⟨MulEquiv.subgroupCongr ?_⟩
    ext x
    exact Iff.intro (fun _ => rfl) (fun _ => rfl)

theorem transfer (s : ∀ i, D i ≃* F i) (h : Compatible D) : Compatible F := by
  obtain ⟨Z, inst, hZ, f, hof, hef⟩ := h
  let p : ∀ i, Z →* F i := fun i => (s i).toMonoidHom.comp (f i)
  have eq : ∀ i, (p i).ker = (f i).ker := by
    intro i
    ext x
    change s i (f i x) = 1 ↔ f i x = 1
    rw [← map_one (s i), (s i).injective.eq_iff]
  refine ⟨Z, inst, hZ, p, fun i => (s i).surjective.comp (hof i), ?_⟩
  intro i j
  exact ⟨(MulEquiv.subgroupCongr (eq i)).trans
    ((Classical.choice (hef i j)).trans (MulEquiv.subgroupCongr (eq j).symm))⟩
end

end FiniteCover

#print axioms FiniteCover.down_onto
#print axioms FiniteCover.quotientFactor
#print axioms FiniteCover.transfer
