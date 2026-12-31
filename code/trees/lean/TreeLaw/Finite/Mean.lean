module

public import TreeLaw.Distance
public import TreeLaw.Bernoulli
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi

/-! Elementary finite probability. All expectations are finite sums,
    even when the index set depends on the experiment. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace TreeLaw

def hit (P : Prop) : ℝ := if P then 1 else 0
@[simp] theorem hit_true {p : Prop} (h : p) : hit p = 1 := ite_eq_left h
@[simp] theorem hit_false {p : Prop} (h : ¬p) : hit p = 0 := ite_eq_right h
theorem hit_mem (P) : 0 ≤ hit P ∧ hit P ≤ 1 := by by_cases h : P <;> simp [h]
theorem hit_imp {P Q : Prop} (h : P → Q) : hit P ≤ hit Q := by
  by_cases p : P
  · simp [p,h p]
  · simpa [p] using (hit_mem Q).1
theorem hit_and (P Q : Prop) : hit (P ∧ Q) = hit P * hit Q := by
  by_cases p : P <;> simp [p,hit]
theorem hit_not (P : Prop) : hit (¬P) = 1 - hit P := by by_cases p : P <;> simp [p]
theorem hit_or (P Q : Prop) : hit (P ∨ Q) = hit P + hit Q - hit (P ∧ Q) := by
  by_cases p : P <;> simp [p]
theorem hit_sum {α : Type} [Fintype α] (p : α → Prop) :
    ∑ x, hit (p x) = ((univ.filter p).card : ℝ) := by
  simp [hit]

structure Dist (α : Type) [Fintype α] where
  pm : α → ℝ
  nn : ∀ x, 0 ≤ pm x
  total : ∑ x, pm x = 1

namespace Dist
variable {α β ι : Type} [Fintype α] [Fintype β]
variable (P : Dist α) (Q : Dist β)

def E (f : α → ℝ) := ∑ x, P.pm x * f x
def pr (p : α → Prop) := P.E fun x => hit (p x)

theorem E_congr {f g : α → ℝ} (h : ∀ x, f x = g x) : P.E f = P.E g := congrArg P.E (funext h)

theorem mono {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : P.E f ≤ P.E g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (P.nn x)

theorem nonneg {f : α → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ P.E f :=
  sum_nonneg fun x _ => mul_nonneg (P.nn x) (h x)

@[simp] theorem const (k : ℝ) : P.E (fun _ => k) = k := by simp [E,← sum_mul,P.total]

theorem upper {f : α → ℝ} {k : ℝ} (h : ∀ x, f x ≤ k) : P.E f ≤ k :=
  (P.mono h).trans_eq (P.const k)

theorem lower {f : α → ℝ} {k : ℝ} (h : ∀ x, k ≤ f x) : k ≤ P.E f :=
  (P.const k).symm.trans_le (P.mono h)

theorem pr_mem (p : α → Prop) : 0 ≤ P.pr p ∧ P.pr p ≤ 1 :=
  ⟨P.nonneg (fun _ => (hit_mem _).1),P.upper (fun _ => (hit_mem _).2)⟩

theorem pr_mono {p q : α → Prop} (h : ∀ x, p x → q x) : P.pr p ≤ P.pr q :=
  P.mono fun x => hit_imp (h x)

theorem mul (k : ℝ) (f : α → ℝ) : P.E (fun x => k * f x) = k * P.E f := by
  simp only [E,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem mul_right (k : ℝ) (f : α → ℝ) : P.E (fun x => f x * k) = P.E f * k := by
  simp only [E,sum_mul,mul_assoc]

theorem add (f g : α → ℝ) : P.E (fun x => f x + g x) = P.E f + P.E g := by
  simp only [E,mul_add,sum_add_distrib]

theorem sub (f g : α → ℝ) : P.E (fun x => f x - g x) = P.E f - P.E g := by
  simp only [E,mul_sub,sum_sub_distrib]

theorem pr_not (p : α → Prop) : P.pr (fun x => ¬p x) = 1 - P.pr p := by
  simp only [pr,hit_not,sub,const]

theorem sum (s : Finset ι) (f : ι → α → ℝ) :
    P.E (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, P.E (f i) := by
  simp only [E,mul_sum]
  exact sum_comm

theorem swap (f : α → β → ℝ) :
    P.E (fun x => Q.E (f x)) = Q.E (fun y => P.E (fun x => f x y)) := by
  simp only [E,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem abs (f : α → ℝ) : |P.E f| ≤ P.E fun x => |f x| := by
  unfold E
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun x _ => by rw [abs_mul,abs_of_nonneg (P.nn _)]

theorem relabel (e : α ≃ β) (pm : ∀ x, Q.pm (e x) = P.pm x)
    (f : α → ℝ) (g : β → ℝ) (eq : ∀ x, g (e x) = f x) : P.E f = Q.E g :=
  Fintype.sum_equiv e _ _ (fun x => by rw [pm,eq])

def flat (α : Type) [Fintype α] [Nonempty α] : Dist α where
  pm _ := (Fintype.card α : ℝ)⁻¹
  nn _ := by positivity
  total := by simp [Fintype.card_ne_zero]

theorem flat_eq [Nonempty α] (f : α → ℝ) :
    (flat α).E f = (∑ x, f x) / Fintype.card α := by
  simp [flat,E,← mul_sum,div_eq_inv_mul]

theorem flat_perm [Nonempty α] (e : Equiv.Perm α) (f : α → ℝ) :
    (flat α).E (fun x => f (e x)) = (flat α).E f := by
  rw [flat_eq,flat_eq,Equiv.sum_comp e f]

def coins (p : α → ℝ) (hp : ∀ i, 0 < p i) (hu : ∀ i, p i < 1) : Dist (Set α) where
  pm := Nested.toss p
  nn s := (Nested.toss.positive p hp hu s).le
  total := Nested.toss.total p

theorem contains (p : α → ℝ) (hp : ∀ i, 0 < p i) (hu : ∀ i, p i < 1) (T : Set α) :
    (coins p hp hu).pr (fun S => T ⊆ S) = ∏ i ∈ T.toFinset, p i := by
  rw [← Nested.toss.inclusion]
  simp [pr,E,hit,Nested.first,coins]

end Dist
end TreeLaw
