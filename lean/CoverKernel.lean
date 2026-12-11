import CoverRelabel
import CoverVertex

/-!
Transport the marked kernel by matching the colours along each edge.
-/

namespace FiniteCover
universe u v w z a b

variable {W : Type u} {H : Type v} {E : Type w} {A : Type z} {K : Type a} {D : Type b}
variable [Group W] [Group H] [Group E] [Group A] [Group K] [Group D] [Finite A]
variable {f : W →* H} {e : E →* H} {g : W →* K} {j : D →* K}

namespace Frame

variable (d : Frame f e A) (q : Frame g j A) (s : Bridge f g)

noncomputable def change (d : Frame f e A) (q : Frame g j A) (s : Bridge f g) :
    Relabel W A where
  vertex := s.vertex
  base := s.base
  label v w := (d.color v w).trans (q.color (s.vertex v) (s.vertex w)).symm

theorem pull_color : (d.change q s).pull q.color = d.color := by
  funext v w
  apply Equiv.ext
  intro a
  let m := q.color (s.vertex v) (s.vertex w)
  exact m.apply_symm_apply (d.color v w a)

theorem change_at {n : W} (hn : f n = 1) : (d.change q s).At n where
  vertex := s.act n hn
  label v w := by
    have ht := (s.ker n).mpr hn
    simp only [change, d.color_invariant hn, s.act n hn, q.color_invariant ht]

theorem kernel_iff (x : Cover W A) : q.decode ((d.change q s).act x) = 1 ↔
    d.decode x = 1 := by
  rw [q.kernel_test, d.kernel_test, Relabel.tip_act, Relabel.gain_act, d.pull_color]
  exact and_congr_left' (s.ker x.tip)

variable [Finite W]

noncomputable def kernelEquiv (d : Frame f e A) (q : Frame g j A) (s : Bridge f g) :
    d.decode.ker ≃* q.decode.ker where
  toFun x := ⟨(d.change q s).act x.val, (d.kernel_iff q s x.val).mpr x.property⟩
  invFun y := ⟨(d.change q s).reverse.act y.val, by
    apply (d.kernel_iff q s _).mp
    rw [Relabel.act_reverse]
    exact y.property⟩
  left_inv x := Subtype.ext (Relabel.reverse_act _ _)
  right_inv y := Subtype.ext (Relabel.act_reverse _ _)
  map_mul' x y := by
    have hx := ((d.kernel_test x.val).mp x.property).1
    exact Subtype.ext ((d.change q s).act_mul _ _ (d.change_at q s hx))

/-- Each prescribed kernel isomorphism at the lower stage lifts to one
on the new kernels, with its action visible at endpoints. -/
theorem endpoint_action (x : d.decode.ker) :
    (d.kernelEquiv q s x).val.tip = s.vertex x.val.tip := rfl

end Frame
end FiniteCover

#print axioms FiniteCover.Frame.pull_color
#print axioms FiniteCover.Frame.change_at
#print axioms FiniteCover.Frame.kernel_iff
#print axioms FiniteCover.Frame.kernelEquiv
