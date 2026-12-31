module

public import TreeLaw.Finite.Cube
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Exponential bounded differences on the fair cube. Averaging over
    one flip reduces the number of relevant coordinates by one. -/
@[expose] public section
noncomputable section
open Classical Finset Real
namespace TreeLaw.Cube
variable {E : Type} [Fintype E]

def localTo (I : Finset E) (f : Set E → ℝ) : Prop :=
  ∀ z z', (∀ e ∈ I, e ∈ z ↔ e ∈ z') → f z = f z'
def smooth (i : E) (f : Set E → ℝ) (z : Set E) := (f z + f (flip i z))/2

omit [Fintype E] in
theorem smooth_pair (i : E) (f : Set E → ℝ) (z : Set E) :
    smooth i f z = (f (insert i z) + f (z \ {i}))/2 := by
  by_cases hi : i ∈ z
  · have h : flip i z = z \ {i} := by
      ext e
      by_cases e' : e = i
      · subst e; simp [hi]
      simp [untouched e',e']
    simp [smooth,h,Set.insert_eq_of_mem hi]
  · have h : z \ {i} = z := by ext e; by_cases a : e = i <;> simp [a,hi]
    rw [smooth,force_eq hi,h,add_comm]

omit [Fintype E] in
theorem smooth_local {i : E} {I : Finset E} {f : Set E → ℝ} (h : localTo (insert i I) f) :
    localTo I (smooth i f) := by
  intro z u eq
  rw [smooth_pair,smooth_pair]
  congr 2
  · apply h
    intro j hj
    rcases mem_insert.mp hj with rfl | jI
    · simp
    · simp only [Set.mem_insert_iff,eq j jI]
  · apply h
    intro j hj
    rcases mem_insert.mp hj with rfl | jI
    · simp
    · simp only [Set.mem_sdiff,eq j jI]

theorem smooth_mean (i : E) (f : Set E → ℝ) : (fair E).E (smooth i f) = (fair E).E f := by
  unfold smooth
  simp only [div_eq_mul_inv,Dist.mul_right,Dist.add,fair_flip]
  ring

omit [Fintype E] in
theorem smooth_bound {f : Set E → ℝ} {c : E → ℝ} (i : E)
    (lip : ∀ j z, |f z - f (flip j z)| ≤ c j) :
    ∀ j z, |smooth i f z - smooth i f (flip j z)| ≤ c j := by
  intro j z
  rw [smooth,smooth,commute i j]
  obtain ⟨l,u⟩ := abs_le.mp (lip j z)
  obtain ⟨l',u'⟩ := abs_le.mp (lip j (flip i z))
  rw [abs_le]
  constructor <;> linarith

theorem exp_mid {x y c : ℝ} (d : |x-y| ≤ c) :
    (exp x + exp y)/2 ≤ exp (c^2/8) * exp ((x+y)/2) := by
  have e : (exp x + exp y)/2 = cosh ((x-y)/2) * exp ((x+y)/2) := by
    rw [cosh_eq,div_mul_eq_mul_div,add_mul,← exp_add,← exp_add]
    ring_nf
  rw [e]
  refine mul_le_mul_of_nonneg_right ((cosh_le_exp_half_sq _).trans
    (exp_le_exp.mpr ?_)) (exp_pos _).le
  have s := sq_le_sq.mpr (d.trans (le_abs_self c))
  linarith

theorem mgf_local (I : Finset E) (f : Set E → ℝ) (c : E → ℝ)
    (dep : localTo I f) (lip : ∀ i z, |f z - f (flip i z)| ≤ c i) :
    (fair E).E (fun z => exp (f z)) ≤ exp ((fair E).E f + (∑ i ∈ I, (c i)^2)/8) := by
  induction I using Finset.induction_on generalizing f with
  | empty =>
    have e : f = fun _ => f ∅ := funext fun z => dep z ∅ (by simp)
    rw [e]
    simp
  | @insert i I hi ih =>
    have ind := ih (smooth i f) (smooth_local dep) (smooth_bound i lip)
    rw [smooth_mean] at ind
    rw [← smooth_mean i (fun z => exp (f z))]
    calc
      _ ≤ (fair E).E (fun z => exp (c i ^ 2 / 8) * exp (smooth i f z)) :=
        Dist.mono _ fun z => exp_mid (lip i z)
      _ ≤ exp (c i^2/8) * exp ((fair E).E f + (∑ j ∈ I, (c j)^2)/8) := by
        rw [Dist.mul]
        exact mul_le_mul_of_nonneg_left ind (exp_pos _).le
      _ = _ := by rw [← exp_add,sum_insert hi]; congr 1; ring

theorem mgf (f : Set E → ℝ) (c : E → ℝ) (lip : ∀ i z, |f z - f (flip i z)| ≤ c i) :
    (fair E).E (fun z => exp (f z)) ≤ exp ((fair E).E f + (∑ i, (c i)^2)/8) :=
  mgf_local univ f c (fun _ _ h => congrArg f (Set.ext fun e => h e (mem_univ _))) lip

end TreeLaw.Cube
