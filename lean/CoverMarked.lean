import CoverLift

/-!
The kernel isomorphism one level down can be prescribed. Restricting the
endpoint map to either new kernel is surjective, also for nonsplit extensions.
-/

namespace FiniteCover

universe u v w z a b
variable {W : Type u} {H : Type v} {E : Type w} {A : Type z} {K : Type a} {D : Type b}
variable [Group W] [Group H] [Group E] [Group A] [Group K] [Group D]
variable {f : W →* H} {e : E →* H} {g : W →* K} {j : D →* K}

theorem Bridge.ofParts_apply (s : Section f) (t : Section g) (k : f.ker ≃* g.ker)
    (b : H ≃ K) (hb : b 1 = 1) (n : f.ker) :
    (ofParts s t k b hb).vertex n.val = (k n).val := by
  have hn : f n.val = 1 := n.property
  have h : s.part n.val = n := by
    apply Subtype.ext
    simp [Section.part, hn, s.at_one]
  change (k (s.part n.val)).val * t.get (b (f n.val)) = (k n).val
  rw [h, hn, hb, t.at_one, mul_one]

theorem Bridge.chosen_apply [Finite W] [Finite H] [Finite K] (s : Section f)
    (t : Section g) (k : f.ker ≃* g.ker) (n : f.ker) :
    (choose s t k).vertex n.val = (k n).val := by
  unfold choose
  apply ofParts_apply

namespace Frame
variable [Finite W] [Finite A]
variable (d : Frame f e A) (q : Frame g j A)

noncomputable def restrict (d : Frame f e A) : d.decode.ker →* f.ker where
  toFun x := ⟨x.val.tip, ((d.kernel_test x.val).mp x.property).1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem restrict_onto : Function.Surjective d.restrict := by
  intro n
  obtain ⟨x, hx, h⟩ := d.pair_lift n.val 1 (by rw [map_one]; exact n.property)
  exact ⟨⟨x, h⟩, Subtype.ext hx⟩

theorem marked [Finite H] [Finite K] (hf : Function.Surjective f)
    (hg : Function.Surjective g) (k : f.ker ≃* g.ker) :
    ∃ r : d.decode.ker ≃* q.decode.ker, ∀ x, q.restrict (r x) = k (d.restrict x) := by
  let s := Section.pick hf
  let t := Section.pick hg
  refine ⟨d.kernelEquiv q (Bridge.choose s t k), fun x => ?_⟩
  exact Subtype.ext (Bridge.chosen_apply s t k (d.restrict x))

end Frame
end FiniteCover

#print axioms FiniteCover.Frame.restrict_onto
#print axioms FiniteCover.Frame.marked
