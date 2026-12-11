import Mathlib.Data.Finite.Card
import CoverDecode

/-!
Two epimorphisms from the same finite group with isomorphic kernels determine
isomorphic pointed sets with their left kernel actions.
-/

namespace FiniteCover
universe u v z

variable {W : Type u} {H : Type v} {K : Type z} [Group W] [Group H] [Group K]
variable {f : W →* H} {g : W →* K}

namespace Section

def part (s : Section f) (w : W) : f.ker :=
  ⟨w * (s.get (f w))⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, s.lift, mul_inv_cancel]⟩

theorem part_one (s : Section f) : s.part 1 = 1 := by
  apply Subtype.ext
  simp [part, s.at_one]

theorem part_mul (s : Section f) (n : f.ker) (x : W) :
    s.part (n.val * x) = n * s.part x := by
  apply Subtype.ext
  change n.val * x * (s.get (f (n.val * x)))⁻¹ = n.val * (x * (s.get (f x))⁻¹)
  rw [map_mul, show f n.val = 1 from n.property, one_mul, mul_assoc]

def coord (s : Section f) : W ≃ f.ker × H where
  toFun w := (s.part w, f w)
  invFun p := p.1.val * s.get p.2
  left_inv w := inv_mul_cancel_right _ _
  right_inv p := by
    have h : f p.1.val = 1 := p.1.property
    apply Prod.ext
    · apply Subtype.ext
      simp [part, h, s.lift]
    · simp [h, s.lift]

theorem card (s : Section f) :
    Nat.card W = Nat.card f.ker * Nat.card H :=
  (Nat.card_congr s.coord).trans (Nat.card_prod _ _)

end Section

/-- A basepoint-preserving reindexing, equivariant at the left kernel. -/
structure Bridge (f : W →* H) (g : W →* K) where
  vertex : Equiv.Perm W
  base : vertex 1 = 1
  ker : ∀ w, g (vertex w) = 1 ↔ f w = 1
  act : ∀ n, f n = 1 → ∀ x, vertex (n * x) = vertex n * vertex x

namespace Bridge

noncomputable def ofParts (s : Section f) (t : Section g) (k : f.ker ≃* g.ker)
    (b : H ≃ K) (hb : b 1 = 1) : Bridge f g where
  vertex := s.coord.trans ((k.toEquiv.prodCongr b).trans t.coord.symm)
  base := by
    change (k (s.part 1)).val * t.get (b (f 1)) = 1
    simp [s.part_one, hb, t.at_one]
  ker w := by
    change g ((k (s.part w)).val * t.get (b (f w))) = 1 ↔ _
    rw [map_mul, show g (k (s.part w)).val = 1 from (k (s.part w)).property,
      t.lift, one_mul]
    exact ⟨fun h => b.injective (h.trans hb.symm), fun h => (congrArg b h).trans hb⟩
  act n hn x := by
    let m : f.ker := ⟨n, hn⟩
    have he : s.part n = m := by
      apply Subtype.ext
      change n * (s.get (f n))⁻¹ = n
      rw [hn, s.at_one, inv_one, mul_one]
    change (k (s.part (n * x))).val * t.get (b (f (n * x))) =
      (k (s.part n)).val * t.get (b (f n)) * ((k (s.part x)).val * t.get (b (f x)))
    rw [show s.part (n * x) = m * s.part x from s.part_mul m x, he,
      map_mul, map_mul, hn, one_mul, hb, t.at_one, mul_one]
    exact mul_assoc _ _ _

noncomputable def choose [Finite W] [Finite H] [Finite K] (s : Section f)
    (t : Section g) (k : f.ker ≃* g.ker) : Bridge f g := by
  classical
  have h : Nat.card H = Nat.card K := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := f.ker))
    rw [← s.card, Nat.card_congr k.toEquiv, ← t.card]
  let b := (Finite.card_eq.mp h).some
  exact ofParts s t k (b.trans (Equiv.swap (b 1) 1)) (Equiv.swap_apply_left _ _)

end Bridge
end FiniteCover

#print axioms FiniteCover.Section.card
#print axioms FiniteCover.Bridge.choose
