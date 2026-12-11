import CoverFactor

/-!
Sufficiency for arbitrary families of finite groups with matching normal
series. The terms are actual subgroups of each ambient group. Number the
terms downwards from the whole group at 0 to the trivial subgroup at n.
Entries with indices above n are irrelevant, and may be filled with ⊥.
-/

namespace FiniteCover
universe u v

variable {I : Type v} [Nonempty I] (G : I → Type u) [∀ i, Group (G i)]
variable [∀ i, Finite (G i)]

/-- The sufficient direction of the compatible-normal-series conjecture,
simultaneously for any nonempty family. Repeated terms are allowed. -/
theorem compatible_normal_series (n : ℕ) (N : ∀ i, ℕ → Subgroup (G i))
    [hn : ∀ i k, (N i k).Normal]
    (start : ∀ i, N i 0 = ⊤) (finish : ∀ i, N i n = ⊥)
    (step : ∀ i k, k < n → N i (k+1) ≤ N i k)
    (matched : ∀ i j k, k < n →
      Nonempty ((N i k ⧸ (N i (k+1)).subgroupOf (N i k)) ≃*
        (N j k ⧸ (N j (k+1)).subgroupOf (N j k)))) :
    Compatible G := by
  letI finiteQuot : ∀ i k, Finite (G i ⧸ N i k) :=
    fun _ _ => Finite.of_surjective QuotientGroup.mk QuotientGroup.mk_surjective
  have layers : ∀ k, k ≤ n → Compatible (fun i => G i ⧸ N i k) := by
    intro k hk
    induction k with
    | zero =>
      apply trivial_compatible
      intro i x
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      apply (QuotientGroup.eq_one_iff g).mpr
      rw [start]
      exact Subgroup.mem_top g
    | succ k ih =>
      have hk' : k < n := hk
      let d := fun i => step i k hk'
      refine compatible_extension (fun i => down (d i)) (fun i => down_onto (d i))
        ?_ (ih hk'.le)
      intro i j
      let t := Classical.choice (matched i j k hk')
      exact ⟨(quotientFactor (d i)).symm.trans (t.trans (quotientFactor (d j)))⟩
  exact transfer (fun i => (QuotientGroup.quotientMulEquivOfEq (finish i)).trans
    QuotientGroup.quotientBot) (layers n le_rfl)

end FiniteCover

#print axioms FiniteCover.compatible_normal_series
