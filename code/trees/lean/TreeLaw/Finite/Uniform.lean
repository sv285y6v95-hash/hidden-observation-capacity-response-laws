module

public import TreeLaw.Finite.Mean
public import TreeLaw.Orientation

/-! Uniform averaging on finite sets and the exact odd-square identity. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace TreeLaw

namespace Dist
variable {α β : Type} [Fintype α] [Fintype β] {s : Finset α} {t : Finset β}

theorem E_on (P : Dist α) {f g : α → ℝ} (h : ∀ x, P.pm x ≠ 0 → f x = g x) :
    P.E f = P.E g := by
  refine sum_congr rfl fun x _ => ?_
  by_cases m : P.pm x = 0
  · simp [m]
  · rw [h x m]

theorem by_mass {P Q : Dist α} (h : P.pm = Q.pm) : P = Q := by
  cases P; cases Q
  congr

def uniform (s : Finset α) (nonempty : s.Nonempty) : Dist α where
  pm x := if x ∈ s then (s.card : ℝ)⁻¹ else 0
  nn x := by split <;> positivity
  total := by
    have h : s.card ≠ 0 := (card_pos.mpr nonempty).ne'
    simp [h]

theorem uniform_on (ne : s.Nonempty) {x} (h : (uniform s ne).pm x ≠ 0) : x ∈ s := by
  by_contra n
  exact h (ite_eq_right n)

theorem uniform_eq (ne : s.Nonempty) (f : α → ℝ) :
    (uniform s ne).E f = (∑ x ∈ s, f x) / s.card := by
  simp [E,uniform,ite_mul,← mul_sum,div_eq_inv_mul]

theorem uniform_relabel (hs : s.Nonempty) (ht : t.Nonempty) (e : α ≃ β)
    (st : ∀ x, e x ∈ t ↔ x ∈ s) (f : α → ℝ) (g : β → ℝ) (eq : ∀ x, g (e x) = f x) :
    (uniform s hs).E f = (uniform t ht).E g := by
  have size : s.card = t.card := card_equiv e (fun x => (st x).symm)
  exact relabel _ _ e (by intro x; simp [uniform,st,← size]) f g eq

theorem flat_of_equal (P : Dist α) [Nonempty α] (h : ∀ x y, P.pm x = P.pm y) :
    P = flat α := by
  apply by_mass
  funext x
  have norm := P.total
  have c : (Fintype.card α : ℝ) * P.pm x = 1 := by
    convert norm using 1
    exact (by simp_rw [show ∀ y, P.pm y = P.pm x from fun y => h y x]; simp)
  exact eq_inv_of_mul_eq_one_right c

theorem fair_contains (T : Set α) :
    (flat (Set α)).pr (fun S => T ⊆ S) = (1/2 : ℝ)^T.toFinset.card := by
  let p : α → ℝ := fun _ => 1/2
  have lo : ∀ i, 0 < p i := by intro; norm_num [p]
  have hi : ∀ i, p i < 1 := by intro; norm_num [p]
  have eq (S : Set α) : (coins p lo hi).pm S = ∏ i, p i := by
    refine prod_congr rfl fun i _ => ?_
    split
    · rfl
    · norm_num [p]
  rw [← (coins p lo hi).flat_of_equal (fun x y => (eq x).trans (eq y).symm),contains]
  simp [p]

theorem fair_bit (i : α) : (flat (Set α)).pr (fun S => i ∈ S) = 1/2 := by
  simpa only [Set.singleton_subset_iff,Set.toFinset_singleton,card_singleton,pow_one]
    using fair_contains ({i} : Set α)

end Dist

namespace Orientation
variable {G E : Type} [Fintype G] [Fintype E] [Nonempty G]

theorem odd_square_identity (F : E → G → ℝ) (σ : E → Equiv.Perm G)
    (odd : ∀ f x, F f (σ f x) = -F f x) :
    (Dist.flat G).E (fun x => (∑ e, F e x)^2) =
      1/2 * ∑ f, ∑ e, (Dist.flat G).E (fun x => F f x * (F e x - F e (σ f x))) := by
  have pair (f e : E) :
      (Dist.flat G).E (fun x => F f x * F e x) =
        1/2 * (Dist.flat G).E (fun x => F f x * (F e x - F e (σ f x))) := by
    rw [Dist.flat_eq,Dist.flat_eq,← odd_pair _ _ _ (odd f)]
    ring
  simp only [pow_two,sum_mul_sum,Dist.sum,pair]
  simp only [mul_sum]

end Orientation
end TreeLaw
