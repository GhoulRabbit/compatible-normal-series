import CoverPath

/-!
Decode the endpoint and the gain of a path in a prescribed extension.
Each pair of vertices sees all the elements of the kernel exactly once.
-/

namespace FiniteCover
universe u v w z

variable {W : Type u} {H : Type v} {E : Type w} {A : Type z}
variable [Group W] [Group H] [Group E] [Group A]

/-- A set-theoretic section preserving the identity. -/
structure Section (e : E →* H) where
  get : H → E
  at_one : get 1 = 1
  lift : ∀ h, e (get h) = h

noncomputable def Section.pick {e : E →* H} (he : Function.Surjective e) :
    Section e := by
  classical
  refine ⟨fun h => if h = 1 then 1 else (he h).choose, if_pos rfl, fun h => ?_⟩
  dsimp only
  split
  · subst h
    exact map_one e
  · exact (he h).choose_spec

structure Frame (f : W →* H) (e : E →* H) (A : Type z) [Group A] where
  sectionE : Section e
  model : A ≃* e.ker

namespace Frame
variable {f : W →* H} {e : E →* H} (d : Frame f e A)

def inc (d : Frame f e A) : A →* E := e.ker.subtype.comp d.model.toMonoidHom

theorem inc_injective : Function.Injective d.inc :=
  fun _ _ h => d.model.injective (Subtype.ext h)

@[simp] theorem inc_drop (a : A) : e (d.inc a) = 1 := (d.model a).property

theorem inc_range (x : E) (h : e x = 1) : ∃ a, d.inc a = x := by
  obtain ⟨a, ha⟩ := d.model.surjective ⟨x, h⟩
  exact ⟨a, congrArg Subtype.val ha⟩

def p (d : Frame f e A) (x : W) : E := d.sectionE.get (f x)

@[simp] theorem p_one : d.p 1 = 1 := by
  rw [p, map_one, d.sectionE.at_one]

@[simp] theorem p_drop (x : W) : e (d.p x) = f x := d.sectionE.lift (f x)

theorem p_invariant {n : W} (hn : f n = 1) (x : W) : d.p (n * x) = d.p x := by
  simp only [p, map_mul, hn, one_mul]

def edgeValue (d : Frame f e A) (v w : W) (a : A) : e.ker :=
  ⟨d.p v * (d.p (v⁻¹ * w) * d.inc a) * (d.p w)⁻¹, by
    rw [MonoidHom.mem_ker]
    simp⟩

def value (d : Frame f e A) : W → W → A → A :=
  fun v w a => d.model.symm (d.edgeValue v w a)

theorem value_rule (v w : W) (a : A) :
    d.inc (d.value v w a) * d.p w = d.p v * (d.p (v⁻¹ * w) * d.inc a) := by
  change (d.model (d.model.symm (d.edgeValue v w a))).val * d.p w = _
  rw [MulEquiv.apply_symm_apply]
  exact inv_mul_cancel_right _ _

theorem value_injective (v w : W) : Function.Injective (d.value v w) := by
  intro a b h
  have t := congrArg (fun z => d.inc z * d.p w) h
  dsimp only at t
  rw [d.value_rule, d.value_rule] at t
  exact d.inc_injective (mul_left_cancel (mul_left_cancel t))

variable [Finite A]

noncomputable def color (d : Frame f e A) : Coloring W A :=
  fun v w => Equiv.ofBijective (d.value v w)
    ⟨d.value_injective v w, Finite.surjective_of_injective (d.value_injective v w)⟩

theorem edge_rule (v w : W) (a : A) :
    d.inc (d.color v w a) * d.p w = d.p v * (d.p (v⁻¹ * w) * d.inc a) :=
  d.value_rule v w a

theorem color_invariant {n : W} (hn : f n = 1) (v w : W) :
    d.color (n * v) (n * w) = d.color v w := by
  apply Equiv.ext
  intro a
  apply d.inc_injective
  apply mul_right_cancel (b := d.p (n * w))
  rw [d.edge_rule, d.p_invariant hn, d.p_invariant hn, d.edge_rule,
    mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem gauge {w : W} {b : Coloring W A → A} (h : Reachable w b) (x : W) :
    d.inc (b (shift x d.color)) * d.p (x * w) =
      d.p x * (d.inc (b d.color) * d.p w) := by
  induction h with
  | nil => simp
  | @snoc v g _ t a ih =>
    simp only [map_mul, shift, mul_assoc, d.edge_rule, mul_inv_rev, inv_mul_cancel_left]
    rw [← mul_assoc _ (d.p (x * v)), ih, mul_assoc, mul_assoc]

noncomputable def decode (d : Frame f e A) : Cover W A →* E where
  toFun x := d.inc (x.gain d.color) * d.p x.tip
  map_one' := by simp
  map_mul' x y := by
    simp only [Cover.gain_mul, Cover.tip_mul, map_mul, mul_assoc]
    rw [d.gauge y.path]

theorem project (x : Cover W A) : e (d.decode x) = f x.tip := by
  change e (d.inc _ * d.p _) = _
  simp

theorem decode_edge (w : W) (a : A) :
    d.decode (Cover.edge w a) = d.p w * d.inc a := by
  change d.inc (d.color 1 w a) * d.p w = _
  rw [d.edge_rule]
  simp

theorem pair_lift (w : W) (y : E) (h : f w = e y) :
    ∃ x : Cover W A, x.tip = w ∧ d.decode x = y := by
  obtain ⟨a, ha⟩ := d.inc_range ((d.p w)⁻¹ * y) (by simp [h])
  exact ⟨Cover.edge w a, rfl, by rw [d.decode_edge, ha, mul_inv_cancel_left]⟩

theorem onto (hf : Function.Surjective f) : Function.Surjective d.decode := by
  intro y
  obtain ⟨w, hw⟩ := hf (e y)
  obtain ⟨x, _, hx⟩ := d.pair_lift w y hw
  exact ⟨x, hx⟩

theorem kernel_test (x : Cover W A) :
    d.decode x = 1 ↔ f x.tip = 1 ∧ x.gain d.color = 1 := by
  constructor
  · intro h
    have hf : f x.tip = 1 := by rw [← d.project, h, map_one]
    refine ⟨hf, d.inc_injective ?_⟩
    change d.inc (x.gain d.color) * d.p x.tip = 1 at h
    rw [p, hf, d.sectionE.at_one, mul_one] at h
    rwa [map_one]
  · rintro ⟨hf, hc⟩
    change d.inc (x.gain d.color) * d.p x.tip = 1
    rw [hc, map_one, p, hf, d.sectionE.at_one, one_mul]

end Frame
end FiniteCover

#print axioms FiniteCover.Frame.edge_rule
#print axioms FiniteCover.Frame.gauge
#print axioms FiniteCover.Frame.project
#print axioms FiniteCover.Frame.pair_lift
#print axioms FiniteCover.Frame.onto
#print axioms FiniteCover.Frame.kernel_test
