import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finite.Prod
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Card

/-!
A finite group of paths. A path remembers its endpoint and its values under
all edge labellings bijective on each bundle of parallel edges. Only directed paths from the identity occur.
-/

namespace FiniteCover

universe u v

abbrev Coloring (W : Type u) (A : Type v) := W → W → Equiv.Perm A

variable {W : Type u} {A : Type v} [Group W]

def shift (x : W) (c : Coloring W A) : Coloring W A :=
  fun s t => c (x * s) (x * t)

@[simp] theorem shift_one (c : Coloring W A) : shift 1 c = c := by
  funext u v
  simp [shift]

theorem shift_mul (x y : W) (c : Coloring W A) :
    shift (x * y) c = shift y (shift x c) := by
  funext u v
  simp [shift, mul_assoc]

variable [Group A]

inductive Reachable : W → (Coloring W A → A) → Prop
  | nil : Reachable 1 (fun _ => 1)
  | snoc {w : W} {f : Coloring W A → A} (h : Reachable w f) (v : W) (a : A) :
      Reachable v (fun c => f c * c w v a)

theorem Reachable.concat {w u : W} {f g : Coloring W A → A}
    (h : Reachable w f) (k : Reachable u g) :
    Reachable (w * u) (fun c => f c * g (shift w c)) := by
  induction k with
  | nil => simpa using h
  | @snoc x j _ v a ih =>
    simpa only [shift, mul_assoc] using ih.snoc (w * v) a

/-- The finite path cover, with all translates evaluated on the same graph. -/
structure Cover (W : Type u) (A : Type v) [Group W] [Group A] where
  tip : W
  gain : Coloring W A → A
  path : Reachable tip gain

namespace Cover

@[ext] theorem ext {x y : Cover W A}
    (e : x.tip = y.tip) (h : ∀ c, x.gain c = y.gain c) : x = y := by
  cases x
  cases y
  congr
  exact funext h

instance [Finite W] [Finite A] : Finite (Cover W A) :=
  by
    classical
    letI := Fintype.ofFinite W
    letI := Fintype.ofFinite A
    exact Finite.of_injective (fun x => (x.tip, x.gain)) fun _ _ h =>
      ext (congrArg Prod.fst h) (congrFun (congrArg Prod.snd h))

instance : One (Cover W A) := ⟨⟨1, fun _ => 1, .nil⟩⟩

instance : Mul (Cover W A) where
  mul x y := ⟨x.tip * y.tip, fun c => x.gain c * y.gain (shift x.tip c),
    x.path.concat y.path⟩

@[simp] theorem tip_one : (1 : Cover W A).tip = 1 := rfl
@[simp] theorem gain_one (c : Coloring W A) : (1 : Cover W A).gain c = 1 := rfl
@[simp] theorem tip_mul (x y : Cover W A) : (x * y).tip = x.tip * y.tip := rfl

theorem gain_mul (x y : Cover W A) (c : Coloring W A) :
    (x * y).gain c = x.gain c * y.gain (shift x.tip c) := rfl

instance : Monoid (Cover W A) where
  one_mul x := by ext1 <;> simp [gain_mul]
  mul_one x := by ext1 <;> simp [gain_mul]
  mul_assoc x y z := by ext1 <;> simp [gain_mul, mul_assoc, shift_mul]

theorem right_cancel (x : Cover W A) :
    Function.Injective fun y : Cover W A => y * x := by
  intro y z h
  have he : y.tip = z.tip := mul_right_cancel (congrArg Cover.tip h)
  refine ext he (fun c => ?_)
  have hc := congrArg (fun w : Cover W A => w.gain c) h
  change y.gain c * x.gain (shift y.tip c) = z.gain c * x.gain (shift z.tip c) at hc
  rw [he] at hc
  exact mul_right_cancel hc

section
variable [Finite W] [Finite A]

theorem exists_left_inv (x : Cover W A) : ∃ y, y * x = 1 :=
  Finite.surjective_of_injective (right_cancel x) 1

noncomputable instance : Group (Cover W A) where
  inv x := (exists_left_inv x).choose
  inv_mul_cancel x := (exists_left_inv x).choose_spec

end

/-- A single edge from the identity is enough to lift each endpoint. -/
def edge (w : W) (a : A) : Cover W A :=
  ⟨w, fun c => c 1 w a, by simpa using (Reachable.nil.snoc w a)⟩

@[simp] theorem tip_edge (w : W) (a : A) : (edge w a).tip = w := rfl

@[simp] theorem gain_edge (w : W) (a : A) (c : Coloring W A) :
    (edge w a).gain c = c 1 w a := rfl

def endpoint (W : Type u) (A : Type v) [Group W] [Group A] :
    Cover W A →* W where
  toFun := tip
  map_one' := rfl
  map_mul' _ _ := rfl

theorem endpoint_onto : Function.Surjective (endpoint W A) :=
  fun x => ⟨edge x 1, rfl⟩

end Cover
end FiniteCover

#print axioms FiniteCover.Reachable.concat
#print axioms FiniteCover.Cover.right_cancel
#print axioms FiniteCover.Cover.exists_left_inv
#print axioms FiniteCover.Cover.endpoint_onto
