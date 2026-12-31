module

public import TreeLaw.Generic.Coordinates

/-!
A rooted tree is given by a root and its forest of children. Each cons
labels the first child by its incoming activity (its vertex activity in
the independent-set case) and retention probability. Sibling order is
inessential. The support and expectations below do not require that
different retained states have different numerical responses.
-/
@[expose] public section
noncomputable section
namespace TreeLaw.Generic
open Classical Finset

inductive Forest where
  | nil
  | cons (a p : ℝ) (kids rest : Forest)

namespace Forest

def acts : Forest → List ℝ
  | nil => []
  | cons a _ C R => a :: (C.acts ++ R.acts)

def sound : Forest → Prop
  | nil => True
  | cons a p C R => 0 < a ∧ 0 < p ∧ p < 1 ∧ C.sound ∧ R.sound

def vals (m : Model) : Forest → Finset ℝ
  | nil => {m.base}
  | cons a _ C R => vals m R ∪ image₂ (fun x y => m.op (m.emit a x) y) (vals m C) (vals m R)

def avg (m : Model) : Forest → (ℝ → ℝ) → ℝ
  | nil, f => f m.base
  | cons a p C R, f => (1-p) * avg m R f +
      p * avg m C (fun x => avg m R (fun y => f (m.op (m.emit a x) y)))

/-- The scalar response, with an atom for every choice yielding the same value summed. -/
def atoms (F : Forest) (m : Model) (b x : ℝ) :=
  F.avg m fun y => if Model.read b y = x then 1 else 0

def support (F : Forest) (m : Model) (b : ℝ) := (F.vals m).image (Model.read b)

variable {C R F G : Forest} {a p b x y z : ℝ} {m : Model}

theorem at_cons : z ∈ (cons a p C R).vals m ↔ z ∈ R.vals m ∨
    ∃ x ∈ C.vals m, ∃ y ∈ R.vals m, m.op (m.emit a x) y = z := by
  simp only [vals,mem_union,mem_image₂]

theorem off (a p : ℝ) (C : Forest) (hy : y ∈ R.vals m) :
    y ∈ (cons a p C R).vals m := at_cons.mpr (.inl hy)

theorem on (a p : ℝ) (hx : x ∈ C.vals m) (hy : y ∈ R.vals m) :
    m.op (m.emit a x) y ∈ (cons a p C R).vals m :=
  at_cons.mpr (.inr ⟨x,hx,y,hy,rfl⟩)

theorem neutral (F : Forest) (m : Model) : m.base ∈ F.vals m := by
  induction F with
  | nil => simp [vals]
  | cons a p C R _ ih => exact off a p C ih

theorem alone (a p : ℝ) (R : Forest) (hx : x ∈ C.vals m) :
    m.emit a x ∈ (cons a p C R).vals m := by simpa using on a p hx (neutral R m)

theorem valid (h : F.sound) (hx : x ∈ F.vals m) : m.valid x := by
  induction F generalizing x with
  | nil =>
    simp only [vals,mem_singleton] at hx
    rw [hx]
    exact m.valid_base
  | cons a p C R ih jh =>
    rcases at_cons.mp hx with r | ⟨u,hu,v,hv,rfl⟩
    · exact jh h.2.2.2.2 r
    · exact m.valid_op (m.valid_emit h.1.le (ih h.2.2.2.1 hu)) (jh h.2.2.2.2 hv)

theorem avg_const (F : Forest) (m : Model) (k : ℝ) : F.avg m (fun _ => k) = k := by
  induction F generalizing k with
  | nil => rfl
  | cons a p C R ih jh =>
    simp only [avg,ih,jh]
    ring

theorem avg_mul (F : Forest) (m : Model) (k : ℝ) (f : ℝ → ℝ) :
    F.avg m (fun x => k * f x) = k * F.avg m f := by
  induction F generalizing f with
  | nil => rfl
  | cons a p C R ih jh =>
    simp only [avg,jh,ih]
    ring

theorem avg_sum {ι : Type} (F : Forest) (m : Model) (s : Finset ι) (f : ι → ℝ → ℝ) :
    F.avg m (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, F.avg m (f i) := by
  induction F generalizing f with
  | nil => rfl
  | cons a p C R ih jh =>
    simp only [avg,jh,ih,mul_sum,sum_add_distrib]

theorem avg_congr {f g : ℝ → ℝ} (eq : ∀ x ∈ F.vals m, f x = g x) :
    F.avg m f = F.avg m g := by
  induction F generalizing f g with
  | nil => exact eq _ (neutral nil m)
  | cons a p C R ih jh =>
    rw [avg,avg,jh (fun y hy => eq y (off a p C hy))]
    congr 2
    exact ih fun x hx => jh fun y hy => eq _ (on a p hx hy)

theorem avg_nonneg {f : ℝ → ℝ} (h : F.sound) (nn : ∀ x ∈ F.vals m, 0 ≤ f x) :
    0 ≤ F.avg m f := by
  induction F generalizing f with
  | nil => exact nn _ (neutral nil m)
  | cons a p C R ih jh =>
    rw [avg]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr h.2.2.1.le)
      (jh h.2.2.2.2 fun y hy => nn _ (off a p C hy)))
      (mul_nonneg h.2.1.le (ih h.2.2.2.1 fun x hx =>
        jh h.2.2.2.2 fun y hy => nn _ (on a p hx hy)))

theorem avg_pos {f : ℝ → ℝ} (h : F.sound) (nn : ∀ x, 0 ≤ f x)
    (hx : x ∈ F.vals m) (pos : 0 < f x) : 0 < F.avg m f := by
  induction F generalizing f x with
  | nil =>
    simp only [vals,mem_singleton] at hx
    rwa [avg,← hx]
  | cons a p C R ih jh =>
    rw [avg]
    have nnR (u) : 0 ≤ R.avg m (fun y => f (m.op (m.emit a u) y)) :=
      avg_nonneg h.2.2.2.2 fun y _ => nn _
    rcases at_cons.mp hx with r | ⟨u,hu,v,hv,rfl⟩
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h.2.2.1) (jh h.2.2.2.2 nn r pos))
        (mul_nonneg h.2.1.le (avg_nonneg h.2.2.2.1 fun u _ => nnR u))
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr h.2.2.1.le) (avg_nonneg h.2.2.2.2 fun y _ => nn y))
        (mul_pos h.2.1 (ih h.2.2.2.1 nnR hu (jh h.2.2.2.2 (fun _ => nn _) hv pos)))

theorem mem_support (h : F.sound) : z ∈ F.support m b ↔ 0 < F.atoms m b z := by
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact avg_pos (f := fun y => if Model.read b y = Model.read b x then 1 else 0)
      h (by intro y; split <;> norm_num) hx (by simp)
  · intro pos
    by_contra n
    have van : F.atoms m b z = 0 := by
      unfold atoms
      refine Eq.trans ?_ (avg_const F m 0)
      apply avg_congr
      intro y hy
      exact ite_eq_right (fun e => n (mem_image.mpr ⟨y,hy,e⟩))
    exact pos.ne' van

end Forest
end TreeLaw.Generic
