module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! Hellinger comparison for independent readouts. Zero-probability bins
require no positivity convention in the proof. -/
@[expose] public section
noncomputable section
namespace TreeLaw.Distance
open Finset Real
variable {Y Z : Type} [Fintype Y] [Fintype Z]

def hell (p q : Y → ℝ) := ∑ y, (√(p y) - √(q y))^2

def affinity (p q : Y → ℝ) := ∑ y, √(p y)*√(q y)

def tv (p q : Y → ℝ) := (∑ y, |p y-q y|)/2

structure Prob (p : Y → ℝ) : Prop where
  pos : ∀ y, 0 ≤ p y
  norm : ∑ y, p y = 1

variable {p q : Y → ℝ} {r s : Z → ℝ}

lemma hell_nonneg (p q : Y → ℝ) : 0 ≤ hell p q := sum_nonneg fun _ _ => sq_nonneg _

theorem complement (hp : Prob p) (hq : Prob q) :
    hell p q = 2 - 2*affinity p q := by
  unfold hell affinity
  simp only [sub_sq,sq_sqrt (hp.pos _),sq_sqrt (hq.pos _), mul_assoc,
    sum_add_distrib,sum_sub_distrib, ← mul_sum,hp.norm,hq.norm]
  ring

theorem tv_bound (hp : Prob p) (hq : Prob q) :
    (tv p q)^2 ≤ 1 - (affinity p q)^2 := by
  let f (y : Y) := |√(p y)-√(q y)|
  let g (y : Y) := √(p y)+√(q y)
  have prod (y : Y) : f y*g y = |p y-q y| := by
    have h : 0 ≤ g y := add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
    unfold f
    rw [← abs_of_nonneg h, ← abs_mul]
    unfold g
    rw [mul_comm,← sq_sub_sq,sq_sqrt (hp.pos y),sq_sqrt (hq.pos y)]
  have fsum : ∑ y, (f y)^2 = 2 - 2*affinity p q := by
    simp only [f,sq_abs]
    exact complement hp hq
  have gsum : ∑ y, (g y)^2 = 2 + 2*affinity p q := by
    simp only [g,add_sq,sq_sqrt (hp.pos _),sq_sqrt (hq.pos _),mul_assoc,
      sum_add_distrib, ← mul_sum,hp.norm,hq.norm,affinity]
    ring
  have cs := sum_mul_sq_le_sq_mul_sq univ f g
  simp only [prod,fsum,gsum] at cs
  unfold tv
  nlinarith only [cs]

theorem square_tv (hp : Prob p) (hq : Prob q) : (tv p q)^2 ≤ hell p q := by
  rw [complement hp hq]
  nlinarith only [tv_bound hp hq,sq_nonneg (1-affinity p q)]

theorem binary_error (hp : Prob p) (hq : Prob q) :
    (affinity p q)^2/4 ≤ (1-tv p q)/2 := by
  nlinarith only [tv_bound hp hq,sq_nonneg (1-tv p q)]

def tensor (p : Y → ℝ) (r : Z → ℝ) (x : Y × Z) := p x.1 * r x.2

lemma tensor_prob (hp : Prob p) (hr : Prob r) : Prob (tensor p r) where
  pos := fun x => mul_nonneg (hp.pos _) (hr.pos _)
  norm := by
    simp only [tensor,Fintype.sum_prod_type, ← mul_sum,hr.norm,mul_one,hp.norm]

lemma tensor_affinity (hp : Prob p) (hq : Prob q) (r s : Z → ℝ) :
    affinity (tensor p r) (tensor q s) = affinity p q * affinity r s := by
  unfold affinity
  rw [Fintype.sum_prod_type, sum_mul_sum]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  simp only [tensor,Real.sqrt_mul (hp.pos _),Real.sqrt_mul (hq.pos _)]
  ring

theorem tensor_bound (hp : Prob p) (hq : Prob q) (hr : Prob r) (hs : Prob s) :
    hell (tensor p r) (tensor q s) ≤ hell p q + hell r s := by
  rw [complement (tensor_prob hp hr) (tensor_prob hq hs),
    tensor_affinity hp hq,complement hp hq,complement hr hs]
  have h := mul_nonneg (hell_nonneg p q) (hell_nonneg r s)
  rw [complement hp hq,complement hr hs] at h
  nlinarith only [h]

lemma root_compare {x y l : ℝ} (hx : 0 ≤ x) (hy : l ≤ y) (hl : 0 ≤ l) :
    l * (√x-√y)^2 ≤ (x-y)^2 := by
  have y0 := hl.trans hy
  have h : l ≤ (√x+√y)^2 := by
    rw [add_sq, sq_sqrt hx,sq_sqrt y0]
    nlinarith [mul_nonneg (sqrt_nonneg x) (sqrt_nonneg y)]
  calc
    _ ≤ (√x+√y)^2 * (√x-√y)^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = _ := by rw [← mul_pow,← sq_sub_sq, sq_sqrt hx,sq_sqrt y0]

lemma centered_bin {x y l a θ B : ℝ} (hx : 0 ≤ x) (hy : l ≤ y)
    (hl : 0 ≤ l) (ha : 0 ≤ a) (hB : a ≤ B*l)
    (eq : x-y = a - θ*l) :
    (√x-√y)^2 ≤ B*a-2*θ*a+θ^2*l := by
  rcases hl.eq_or_lt with e|e
  · rw [← e, mul_zero,sub_zero] at eq
    rw [← e,mul_zero] at hB
    have a0 := le_antisymm hB ha
    rw [a0] at eq
    simp [sub_eq_zero.mp eq,a0,← e]
  · have bound := root_compare hx hy hl
    rw [eq] at bound
    apply le_of_mul_le_mul_left _ e
    nlinarith only [bound,mul_le_mul_of_nonneg_right hB ha]

/-- Categorical mass a is suppressed and filled in with a common distribution
proportional to l. B is a uniform upper bound on the removed-to-common ratio. -/
theorem discard (l a : Y → ℝ) {B θ : ℝ}
    (hx : ∀ y, 0 ≤ p y) (hy : ∀ y, l y ≤ q y)
    (hl : ∀ y, 0 ≤ l y) (ha : ∀ y, 0 ≤ a y)
    (hB : ∀ y, a y ≤ B * l y)
    (eq : ∀ y, p y - q y = a y - θ * l y)
    (average : θ * ∑ y, l y = ∑ y, a y) :
    hell p q ≤ B * ∑ y, a y := by
  apply (sum_le_sum (s:=univ) fun y _ => centered_bin (hx y) (hy y)
    (hl y) (ha y) (hB y) (eq y)).trans
  rw [sum_add_distrib,sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  have bp := mul_nonneg (sq_nonneg θ) (sum_nonneg (s:=univ) fun y _ => hl y)
  nlinarith only [bp,congrArg (fun x => θ*x) average]

end TreeLaw.Distance
