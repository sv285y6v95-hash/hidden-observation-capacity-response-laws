module

public import TreeLaw.Orientation

/-! A uniform quadratic bound for the discrepancy between the two orientations
of the hidden-coordinate loss. No independence is assumed among those losses. -/
@[expose] public section
noncomputable section
namespace TreeLaw.Orientation
open Finset TreeLaw.Exposure
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

lemma product_bound {u a : K} (x b : K) (hu : 0 ≤ u ∧ u ≤ 1) (ha : 0 ≤ a ∧ a ≤ 1) :
    |a*x - b*u| ≤ |x-u| + |a-b| := by
  rw [show a*x-b*u=a*(x-u)+(a-b)*u by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ha.1,abs_of_nonneg hu.1]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha.2)
    (mul_le_of_le_one_right (abs_nonneg _) hu.2)

lemma imbalance_lip {ζ u v : K} (hz : 0 < ζ) (x y : K)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    ζ*|imbalance ζ x y - imbalance ζ u v| ≤ (1+ζ)*(|x-u|+|y-v|) := by
  have px := product_bound x (weight ζ u v) hu (bounds hz x y)
  have py := product_bound y (weight ζ v u) hv (bounds hz y x)
  have h :
      |imbalance ζ x y - imbalance ζ u v| ≤
        (|x-u|+|weight ζ x y-weight ζ u v|)+(|y-v|+|weight ζ y x-weight ζ v u|) := by
    unfold imbalance
    rw [show weight ζ x y*x-weight ζ y x*y-(weight ζ u v*u-weight ζ v u*v) =
         (weight ζ x y*x-weight ζ u v*u) + -(weight ζ y x*y-weight ζ v u*v) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_neg]
    exact add_le_add px py
  have le := mul_le_mul_of_nonneg_left h hz.le
  linarith only [le,lipschitz hz x y u v,lipschitz hz y x v u]

variable {G E : Type} [Fintype G] [Fintype E]
variable (σ : E → Equiv.Perm G) (δ : G → E → K)

def flow (ζ : K) (e : E) (g : G) := imbalance ζ (δ g e) (δ (σ e g) e)

omit [Fintype E] in
theorem variation_sum {ζ : K} (hz : 0 < ζ)
    (valid : ∀ g e, 0 ≤ δ g e ∧ δ g e ≤ 1)
    (comm : ∀ e f g, σ e (σ f g) = σ f (σ e g))
    (f e : E) :
    ζ * ∑ g, |flow σ δ ζ e g - flow σ δ ζ e (σ f g)| ≤
    2*(1+ζ)*∑ g, |δ g e - δ (σ f g) e| := by
  let a (g : G) := |δ g e - δ (σ f g) e|
  have local_bound (g : G) :
      ζ * |flow σ δ ζ e g - flow σ δ ζ e (σ f g)| ≤ (1+ζ)*(a g + a (σ e g)) := by
    unfold flow a
    rw [comm e f]
    exact imbalance_lip hz _ _ (valid _ _) (valid _ _)
  rw [mul_sum]
  apply (sum_le_sum fun g _ => local_bound g).trans
  rw [← mul_sum, sum_add_distrib, Equiv.sum_comp]
  change (1+ζ)*((∑ g, a g)+∑ g, a g) ≤ 2*(1+ζ)*∑ g, a g
  exact le_of_eq (by ring)

theorem cube_bound {ζ R : K} (hz : 0 < ζ)
    (valid : ∀ g e, 0 ≤ δ g e ∧ δ g e ≤ 1)
    (comm : ∀ e f g, σ e (σ f g) = σ f (σ e g))
    (inv : ∀ e g, σ e (σ e g) = g)
    (change : ∀ f g, ∑ e, |δ g e - δ (σ f g) e| ≤ R) :
    ζ * ∑ g, (∑ e, flow σ δ ζ e g)^2 ≤
    ∑ _ : E, ∑ _ : G, (1+ζ)*R := by
  have odd (e : E) (g : G) : flow σ δ ζ e (σ e g) = -flow σ δ ζ e g := by
    unfold flow imbalance
    rw [inv]
    ring
  have unit (e : E) (g : G) : |flow σ δ ζ e g| ≤ 1 :=
    imbalance_unit hz (valid g e) (valid _ e)
  have bd := mul_le_mul_of_nonneg_left (odd_square _ _ odd unit) hz.le
  apply le_of_mul_le_mul_left _ (show (0:K)<2 by norm_num)
  rw [← mul_assoc, mul_comm 2, mul_assoc]
  apply bd.trans
  rw [mul_sum, mul_sum (a:=2)]
  apply sum_le_sum
  intro f _
  rw [mul_sum]
  apply (sum_le_sum fun e _ => variation_sum σ δ hz valid comm f e).trans
  rw [← mul_sum, sum_comm, mul_sum, mul_sum (a:=2)]
  apply sum_le_sum
  intro g _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (change f g) (by positivity)) (by norm_num)

theorem channel_bound {S Y : Type} [Fintype S] [Fintype Y]
    {q L τ ζ : K} {d : Sampler S E K q L} (c : G → Local d Y)
    (ht : 0 < τ) (hz : 0 < ζ) (hq : 0 < q)
    (comm : ∀ e f g, σ e (σ f g) = σ f (σ e g))
    (inv : ∀ e g, σ e (σ e g) = g)
    (loc : ∀ f g, (c g).Avoid (c (σ f g)) f) :
    ζ * ∑ g, (∑ e, flow σ (fun a => (c a).law.loss τ) ζ e g)^2 ≤
    ∑ _ : E, ∑ _ : G, (1+ζ)*(8*L) :=
  cube_bound σ _ hz (fun g e => (c g).law.loss_range ht hq e)
    comm inv (fun f g => (c g).local_stability _ ht hq f (loc f g))

end TreeLaw.Orientation
