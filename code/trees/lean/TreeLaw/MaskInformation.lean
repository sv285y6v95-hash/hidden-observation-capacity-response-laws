module

public import TreeLaw.Identification
public import Mathlib.Tactic.Linarith

/-!
What an arbitrary full-support mask law can tell us. Two nested iid
reports factor through the distribution of the feasible core. For an
injective response they have exactly that information. In particular,
the raw inclusion probability of v is identifiable throughout the class
of positive mask laws precisely when the singleton {v} is feasible.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace TreeLaw.Nested
variable {α β K : Type} [Fintype α] [Field K]

namespace Channel
variable (c : Channel α β)

omit [Fintype α] in
theorem meet (S T : Set α) :
    c.core (S ∩ T) = c.core (c.core S ∩ c.core T) := by
  apply Set.Subset.antisymm
  · have h := c.mono (Set.subset_inter
      (c.mono (show S ∩ T ⊆ S from Set.inter_subset_left))
      (c.mono (show S ∩ T ⊆ T from Set.inter_subset_right)))
    rwa [c.fixed] at h
  · exact c.mono (Set.inter_subset_inter (c.inside S) (c.inside T))

def stateMass (w : Set α → K) (A : Set α) := first w fun S => c.core S = A

theorem sum_states (w : Set α → K) (f : Set α → K) :
    ∑ S, w S * f (c.core S) = ∑ A, c.stateMass w A * f A := by
  unfold stateMass first
  simp_rw [sum_mul]
  rw [sum_comm (s := univ) (t := univ)]
  apply sum_congr rfl
  intro S _
  simp

theorem report_factor (w : Set α → K) (P : β → β → Prop) :
    c.report w P =
      ∑ A : Set α, c.stateMass w A *
        ∑ B : Set α, c.stateMass w B * (if P (c.tag A) (c.out (A ∩ B)) then 1 else 0) := by
  rw [← c.sum_states]
  unfold report
  refine sum_congr rfl fun S _ => ?_
  rw [← c.sum_states,mul_sum]
  refine sum_congr rfl fun T _ => ?_
  have h : c.out (S ∩ T) = c.out (c.core S ∩ c.core T) := congrArg c.tag (c.meet S T)
  rw [h]
  change _ = w S * (w T * (if P (c.out S) (c.out (c.core S ∩ c.core T)) then 1 else 0))
  split <;> simp

theorem same_report {w w' : Set α → K} (h : c.stateMass w = c.stateMass w') :
    c.report w = c.report w' := by
  funext P
  rw [c.report_factor,c.report_factor,h]

theorem mass_read (h : c.Faithful) (w : Set α → K) (norm : ∑ S, w S = 1) (A : Set α) :
    c.stateMass w A = if c.core A = A then c.report w (fun x _ => x = c.out A) else 0 := by
  unfold stateMass first
  split
  · next ha =>
    rw [report]
    refine sum_congr rfl fun S _ => ?_
    have iff : c.out S = c.out A ↔ c.core S = A :=
      ⟨fun e => (h S A e).trans ha,fun e => congrArg c.tag (e.trans ha.symm)⟩
    simp only [iff]
    by_cases e : c.core S = A <;> simp [e,← mul_sum,norm]
  · next ha =>
    apply sum_eq_zero
    intro S _
    have ne : c.core S ≠ A := fun e => ha (by rw [← e,c.fixed])
    exact ite_eq_right ne

theorem information (h : c.Faithful) (w w' : Set α → K)
    (norm : ∑ S, w S = 1) (norm' : ∑ S, w' S = 1) :
    (∀ x y, Report.atom (c.report w) x y = Report.atom (c.report w') x y) ↔
      c.stateMass w = c.stateMass w' := by
  constructor
  · intro atoms
    have law := c.report_eq_of_atoms w c w' atoms
    funext A
    rw [c.mass_read h w norm,c.mass_read h w' norm',law]
  · intro states x y
    rw [c.same_report states]

end Channel

variable [LinearOrder K] [IsStrictOrderedRing K]
def positiveLaw (w : Set α → K) : Prop := (∀ S, 0 < w S) ∧ (∑ S, w S) = 1

def marginal (w : Set α → K) (v : α) := first w fun S => v ∈ S

def spike (w : Set α → K) (A S : Set α) := (w S + if S = A then 1 else 0) / 2

theorem spike_law {w : Set α → K} (h : positiveLaw w) (A : Set α) :
    positiveLaw (spike w A) := by
  constructor
  · intro S
    unfold spike
    split <;> have := h.1 S <;> positivity
  · unfold spike
    simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib,h.2]
    norm_num

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem spike_mass (w : Set α → K) (A : Set α) (P : Set α → Prop) :
    first (spike w A) P = (first w P + if P A then 1 else 0) / 2 := by
  unfold first
  have split (S : Set α) : (if P S then spike w A S else 0) =
      ((if P S then w S else 0) + if S = A then (if P A then 1 else 0) else 0) / 2 := by
    by_cases e : S = A
    · subst S
      by_cases q : P A <;> simp [spike,q]
    · by_cases q : P S <;> simp [spike,e,q]
  simp_rw [split]
  simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib]
  simp

namespace Channel
variable (c : Channel α β)

def Determines (K : Type) [Field K] [LinearOrder K] (v : α) : Prop :=
  ∀ w w' : Set α → K, positiveLaw w → positiveLaw w' →
    (∀ x y, Report.atom (c.report w) x y = Report.atom (c.report w') x y) →
    marginal w v = marginal w' v

theorem ambiguous (w : Set α → K) (hw : positiveLaw w) (v : α)
    (bad : c.core {v} ≠ {v}) :
    ∃ u z : Set α → K, positiveLaw u ∧ positiveLaw z ∧ c.report u = c.report z ∧
      marginal z v = marginal u v + 1/2 := by
  have core0 : c.core ∅ = ∅ := Set.eq_empty_of_subset_empty (c.inside _)
  have same : c.core {v} = c.core ∅ := by
    rw [core0]
    apply Set.eq_empty_of_forall_notMem
    intro i hi
    have iv : i = v := c.inside _ hi
    exact bad (Set.Subset.antisymm (c.inside _) (Set.singleton_subset_iff.mpr (iv ▸ hi)))
  refine ⟨spike w ∅,spike w {v},spike_law hw _,spike_law hw _,c.same_report ?_,?_⟩
  · funext A
    rw [stateMass,stateMass,spike_mass,spike_mass,same]
  · rw [marginal,marginal,spike_mass,spike_mass]
    simp
    ring

theorem determines_iff (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (h : c.Faithful) (v : α) : c.Determines K v ↔ c.core {v} = {v} := by
  constructor
  · intro enough
    by_contra bad
    let p : α → K := fun _ => 1/2
    have hp : positiveLaw (toss p) :=
      ⟨toss.positive p (by intro; norm_num [p]) (by intro; norm_num [p]),toss.total p⟩
    obtain ⟨u,z,hu,hz,eq,shift⟩ := c.ambiguous _ hp v bad
    have m := enough u z hu hz (fun x y => by rw [eq])
    linarith
  · intro fix u z hu hz atoms
    have law := c.report_eq_of_atoms u c z atoms
    have read (w : Set α → K) (hw : positiveLaw w) :
        Report.a (c.report w) (c.out {v}) = marginal w v := by
      rw [c.observed_first w hw.1 hw.2,c.upper_mass w h,fix]
      simp only [Set.singleton_subset_iff,marginal]
    rw [← read u hu,← read z hz,law]

end Channel

theorem Antimatroid.marginal_iff (F : Antimatroid α) (r : Set α → β)
    (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (h : F.Distinguishes r) (v : α) :
    (F.channel r).Determines K v ↔ F.good {v} :=
  ((F.channel r).determines_iff K ((F.faithful_iff r).mpr h) v).trans (F.fixed_iff _)

end TreeLaw.Nested
