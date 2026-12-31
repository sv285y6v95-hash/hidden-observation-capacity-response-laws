module

public import TreeLaw.UnequalMasks

/-! Three boundary cases for the square-mass criterion. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace TreeLaw.Nested

namespace Antimatroid
variable {α β : Type}
theorem Distinguishes.separates {F : Antimatroid α} {r : Set α → β}
    (h : F.Distinguishes r) : F.Separates r := by
  intro v P path T gt sub eq
  exact (Set.ssubset_iff_subset_ne.mp sub).2 (h _ _ gt path.1 eq)

def free (α : Type) : Antimatroid α where
  good _ := True
  empty := trivial
  union _ _ := trivial
  peel := by
    rintro _ _ ⟨v,m⟩
    exact ⟨v,m,trivial⟩

def loops (α : Type) : Antimatroid α where
  good S := S = ∅
  empty := rfl
  union := by rintro _ _ rfl rfl; simp
  peel := by rintro _ rfl ⟨_,m⟩; exact m.elim

def chain : Antimatroid Bool where
  good S := true ∈ S → false ∈ S
  empty := by simp
  union := by
    intro A B a b h
    exact Or.imp a b h
  peel := by
    intro B _ ne
    by_cases ht : true ∈ B
    · exact ⟨true,ht,fun e => (e.2 rfl).elim⟩
    · obtain ⟨v,m⟩ := ne
      exact ⟨v,m,fun e => (ht e.1).elim⟩

end Antimatroid

namespace SquareBoundary
open Antimatroid

/-- Free one-element antimatroid, injective labels, independent full-support
    masks, but the two retention probabilities differ. -/
theorem unequal_draws :
    let F := free Unit
    let p : Unit → ℚ := fun _ => 1/2
    let q : Unit → ℚ := fun _ => 1/3
    F.Spans ∧ F.Separates id ∧ F.Distinguishes id ∧
      positiveLaw (toss p) ∧ positiveLaw (toss q) ∧
      ¬ Report.passes ((F.channel id).pair (toss p) (toss q)) := by
  intro F p q
  have sf : F.Spans := fun v => ⟨Set.univ,trivial,Set.mem_univ v⟩
  have dr : F.Distinguishes id := fun _ _ _ _ e => e
  have pl : ∀ i, 0 < p i := by intro; norm_num [p]
  have pu : ∀ i, p i < 1 := by intro; norm_num [p]
  have ql : ∀ i, 0 < q i := by intro; norm_num [q]
  have qu : ∀ i, q i < 1 := by intro; norm_num [q]
  refine ⟨sf,dr.separates,dr,⟨toss.positive p pl pu,toss.total p⟩,
    ⟨toss.positive q ql qu,toss.total q⟩,?_⟩
  rw [(F.channel id).square_iff_rates p q pl pu ql qu
    ((F.faithful_iff id).mpr dr) (F.accessible id) (F.ground sf)]
  intro eq
  have := congrFun eq ()
  norm_num [p,q] at this

/-- Every element is exposed. Even a successful square test with iid
    full-support masks does not identify the second marginal here. -/
theorem dependent_coordinates :
    let F := chain
    F.Spans ∧ F.Separates id ∧ F.Distinguishes id ∧
      ∃ w z : Set Bool → ℚ, positiveLaw w ∧ positiveLaw z ∧
        Report.passes (F.table id w) ∧ F.table id w = F.table id z ∧
        marginal z true = marginal w true + 1/2 := by
  intro F
  have sf : F.Spans := fun v => ⟨Set.univ,fun _ => Set.mem_univ _,Set.mem_univ v⟩
  have dr : F.Distinguishes id := fun _ _ _ _ e => e
  let p : Bool → ℚ := fun _ => 1/2
  have hp : positiveLaw (toss p) :=
    ⟨toss.positive p (by intro; norm_num [p]) (by intro; norm_num [p]),toss.total p⟩
  have bad : F.core {true} ≠ {true} := by
    rw [Ne,F.fixed_iff]
    simp [F,chain]
  obtain ⟨w,z,hw,hz,eq,shift⟩ := (F.channel id).ambiguous _ hp true bad
  exact ⟨sf,dr.separates,dr,w,z,hw,hz,
    (F.square_law id w hw.1 hw.2 dr.separates).mpr dr,eq,shift⟩

/-- The definition without spanning allows an arbitrary number of loops. -/
theorem constant_table {α : Type} [Fintype α] (p : α → ℚ) :
    (loops α).table (fun _ => ()) (toss p) =
      fun P => if P () () then 1 else 0 := by
  funext P
  unfold Antimatroid.table Channel.report Channel.out
  change (∑ S : Set α, ∑ T : Set α, if P () () then toss p S * toss p T else 0) = _
  by_cases h : P () () <;> simp [h,← mul_sum,toss.total]

theorem invisible_ground :
    let p : Empty → ℚ := fun _ => 1/2
    let q : Unit → ℚ := fun _ => 1/2
    let r := fun _ : Set Empty => ()
    let s := fun _ : Set Unit => ()
    (loops Empty).Distinguishes r ∧ (loops Unit).Distinguishes s ∧
    positiveLaw (toss p) ∧ positiveLaw (toss q) ∧
    Report.passes ((loops Empty).table r (toss p)) ∧
    (loops Empty).table r (toss p) = (loops Unit).table s (toss q) ∧
    ¬ Nonempty (Empty ≃ Unit) := by
  intro p q r s
  have dr : (loops Empty).Distinguishes r := fun _ _ a b _ => Eq.trans a (Eq.symm b)
  have ds : (loops Unit).Distinguishes s := fun _ _ a b _ => Eq.trans a (Eq.symm b)
  have hp : positiveLaw (toss p) :=
    ⟨toss.positive p (by intro; norm_num [p]) (by intro; norm_num [p]),toss.total p⟩
  have hq : positiveLaw (toss q) :=
    ⟨toss.positive q (by intro; norm_num [q]) (by intro; norm_num [q]),toss.total q⟩
  refine ⟨dr,ds,hp,hq,((loops Empty).square_law r _ hp.1 hp.2 dr.separates).mpr dr,
    (constant_table p).trans (constant_table q).symm,?_⟩
  rintro ⟨e⟩
  exact (e.symm ()).elim

end SquareBoundary
end TreeLaw.Nested
