import CoverPath

/-!
Changing coordinates on the directed multigraph. No multiplicative property of
the vertex permutation away from the specified subgroup is used.
-/

namespace FiniteCover
universe u v

structure Relabel (W : Type u) (A : Type v) [Group W] where
  vertex : Equiv.Perm W
  base : vertex 1 = 1
  label : W → W → Equiv.Perm A

variable {W : Type u} {A : Type v} [Group W]

namespace Relabel

def reverse (s : Relabel W A) : Relabel W A where
  vertex := s.vertex.symm
  base := s.vertex.symm_apply_eq.mpr s.base.symm
  label v w := (s.label (s.vertex.symm v) (s.vertex.symm w)).symm

def pull (s : Relabel W A) (c : Coloring W A) : Coloring W A :=
  fun v w => (s.label v w).trans (c (s.vertex v) (s.vertex w))

@[simp] theorem pull_reverse (s : Relabel W A) (c : Coloring W A) :
    s.pull (s.reverse.pull c) = c := by
  funext v w
  apply Equiv.ext
  intro a
  simp [pull, reverse]

@[simp] theorem reverse_pull (s : Relabel W A) (c : Coloring W A) :
    s.reverse.pull (s.pull c) = c := by
  funext v w
  apply Equiv.ext
  intro a
  simp [pull, reverse]

structure At (s : Relabel W A) (n : W) : Prop where
  vertex : ∀ x, s.vertex (n * x) = s.vertex n * s.vertex x
  label : ∀ v w, s.label (n * v) (n * w) = s.label v w

theorem At.pull_shift {s : Relabel W A} {n : W} (h : s.At n) (c : Coloring W A) :
    shift n (s.pull c) = s.pull (shift (s.vertex n) c) := by
  funext v w
  apply Equiv.ext
  intro a
  simp only [pull, shift, h.vertex, h.label]

variable [Group A]

theorem transport (s : Relabel W A) {w : W} {f : Coloring W A → A}
    (h : Reachable w f) : Reachable (s.vertex w) (fun c => f (s.pull c)) := by
  induction h with
  | nil =>
    rw [s.base]
    exact Reachable.nil
  | @snoc x g _ y a ih => exact ih.snoc (s.vertex y) (s.label x y a)

def act (s : Relabel W A) (x : Cover W A) : Cover W A :=
  ⟨s.vertex x.tip, fun c => x.gain (s.pull c), s.transport x.path⟩

@[simp] theorem tip_act (s : Relabel W A) (x : Cover W A) :
    (s.act x).tip = s.vertex x.tip := rfl

@[simp] theorem gain_act (s : Relabel W A) (x : Cover W A) (c : Coloring W A) :
    (s.act x).gain c = x.gain (s.pull c) := rfl

@[simp] theorem reverse_act (s : Relabel W A) (x : Cover W A) :
    s.reverse.act (s.act x) = x := by
  ext1
  · simp [reverse]
  · simp

@[simp] theorem act_reverse (s : Relabel W A) (x : Cover W A) :
    s.act (s.reverse.act x) = x := by
  ext1
  · simp [reverse]
  · simp

theorem act_mul (s : Relabel W A) (x y : Cover W A) (h : s.At x.tip) :
    s.act (x * y) = s.act x * s.act y := by
  ext1 <;> simp only [tip_act, Cover.tip_mul, h.vertex, gain_act, Cover.gain_mul,
    h.pull_shift]

end Relabel
end FiniteCover

#print axioms FiniteCover.Relabel.transport
#print axioms FiniteCover.Relabel.reverse_act
#print axioms FiniteCover.Relabel.act_reverse
#print axioms FiniteCover.Relabel.act_mul
