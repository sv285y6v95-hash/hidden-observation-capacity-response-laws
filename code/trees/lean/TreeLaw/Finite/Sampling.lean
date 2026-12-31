module

public import TreeLaw.Finite.Uniform

/-! Sampling with and without conditioning. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace TreeLaw.Dist
variable {α β ι : Type} [Fintype α] [Fintype β]
variable (P : Dist α)

def pure (a : α) : Dist α where
  pm x := if x = a then 1 else 0
  nn x := by split <;> norm_num
  total := by simp

theorem pure_E (a : α) (f : α → ℝ) : (pure a).E f = f a := by
  simp [E,pure]

def mix (Q : α → Dist β) : Dist β where
  pm y := P.E fun x => (Q x).pm y
  nn y := P.nonneg fun _ => nn _ y
  total := by
    rw [← sum]
    simp [total]

theorem mix_E (Q : α → Dist β) (f : β → ℝ) :
    (P.mix Q).E f = P.E (fun x => (Q x).E f) := by
  change (∑ y, P.E (fun x => (Q x).pm y) * f y) =
    P.E fun x => ∑ y, (Q x).pm y * f y
  simp only [sum,mul_right]

def map (f : α → β) := P.mix (fun x => pure (f x))

theorem map_E (f : α → β) (g : β → ℝ) :
    (P.map f).E g = P.E (fun x => g (f x)) := by simp only [map,mix_E,pure_E]

theorem map_on {f g : α → β} (eq : ∀ x, P.pm x ≠ 0 → f x = g x) : P.map f = P.map g := by
  apply by_mass
  funext y
  exact P.E_on (fun x hx => by dsimp only; rw [eq x hx])

theorem map_support {f : α → β} {b : β} (h : (P.map f).pm b ≠ 0) :
    ∃ a, P.pm a ≠ 0 ∧ f a = b := by
  by_contra! no
  apply h
  refine Eq.trans ?_ (P.const 0)
  apply P.E_on
  intro a ha
  exact ite_eq_right (Ne.symm (no a ha))

theorem mix_support {Q : α → Dist β} {b : β} (h : (P.mix Q).pm b ≠ 0) :
    ∃ a, P.pm a ≠ 0 ∧ (Q a).pm b ≠ 0 := by
  by_contra! no
  exact h ((P.E_on no).trans (P.const 0))

def pair (Q : Dist β) : Dist (α × β) where
  pm ab := P.pm ab.1 * Q.pm ab.2
  nn ab := mul_nonneg (P.nn _) (Q.nn _)
  total := by rw [Fintype.sum_prod_type]; simp [← Finset.mul_sum,total]

theorem pair_E (Q : Dist β) (f : α × β → ℝ) :
    (P.pair Q).E f = P.E (fun x => Q.E (fun y => f (x,y))) := by
  rw [E,Fintype.sum_prod_type]
  simp only [E,pair,Finset.mul_sum,mul_assoc]

variable [Fintype ι] [DecidableEq ι]
def product (T : ι → Dist α) : Dist (ι → α) where
  pm v := ∏ i, (T i).pm (v i)
  nn v := prod_nonneg fun i _ => (T i).nn _
  total := by rw [← Fintype.prod_sum (fun i x => (T i).pm x)]; simp [total]

theorem product_E (T : ι → Dist α) (f : ι → α → ℝ) :
    (product T).E (fun v => ∏ i, f i (v i)) = ∏ i, (T i).E (f i) := by
  simp only [E,product,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (T i).pm x * f i x)).symm

theorem product_pr (T : ι → Dist α) (p : ι → α → Prop) :
    (product T).pr (fun v => ∀ i, p i (v i)) = ∏ i, (T i).pr (p i) := by
  unfold pr
  rw [← product_E]
  apply E_congr
  intro v
  by_cases h : ∀ i, p i (v i)
  · simp [h]
  · rw [hit_false h]
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ i) (hit_false hi)).symm

def iid (n : ℕ) := product (ι := Fin n) (fun _ => P)

theorem iid_pr (n : ℕ) (p : α → Prop) :
    (P.iid n).pr (fun v => ∀ i, p (v i)) = (P.pr p)^n := by
  simp only [iid,product_pr _ (fun _ => p),prod_const,card_univ,Fintype.card_fin]

end TreeLaw.Dist
