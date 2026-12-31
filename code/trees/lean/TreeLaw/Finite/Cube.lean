module

public import TreeLaw.Finite.Sampling

/-! Elementary operations on a uniform Boolean cube. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace TreeLaw.Cube
variable {E : Type}
def toggle (a z : Set E) : Set E := {i | (i ∈ a ↔ i ∉ z)}

theorem toggle_twice (a z : Set E) : toggle a (toggle a z) = z := by
  ext i
  by_cases a' : i ∈ a <;> by_cases b : i ∈ z <;> simp [toggle,a',b]

def xorBy (a : Set E) : Equiv.Perm (Set E) :=
  ⟨toggle a,toggle a,toggle_twice a,toggle_twice a⟩

def flip (i : E) := xorBy {i}

@[simp] theorem mem_flip (i : E) (z : Set E) : i ∈ flip i z ↔ i ∉ z := by
  simp [flip,xorBy,toggle]

theorem untouched {i j : E} (ne : j ≠ i) (z : Set E) :
    j ∈ flip i z ↔ j ∈ z := by simp [flip,xorBy,toggle,ne]

@[simp] theorem twice (i : E) (z : Set E) : flip i (flip i z) = z := toggle_twice _ _

theorem commute (i j : E) (z : Set E) : flip i (flip j z) = flip j (flip i z) := by
  by_cases e : i = j
  · rw [e]
  ext k
  by_cases a : k = i
  · subst k; simp [untouched e]
  by_cases b : k = j
  · subst k; simp [untouched a]
  simp [untouched a,untouched b]

theorem insert_flip (i : E) (z : Set E) : insert i (flip i z) = insert i z := by
  ext k
  by_cases e : k = i <;> simp [e,untouched]

theorem insert_other {i j : E} (ne : i ≠ j) (z : Set E) :
    insert j (flip i z) = flip i (insert j z) := by
  ext k
  by_cases h : k = i
  · subst k; simp [ne]
  simp [untouched h]

theorem force_eq {i : E} {z : Set E} (absent : i ∉ z) : flip i z = insert i z := by
  ext k
  by_cases h : k = i
  · subst k; simp [absent]
  simp [h,untouched h]

variable [Fintype E]

abbrev fair (E : Type) [Fintype E] := Dist.flat (Set E)

theorem fair_flip (i : E) (f : Set E → ℝ) :
    (fair E).E (fun z => f (flip i z)) = (fair E).E f := Dist.flat_perm _ _

theorem force (i : E) (f : Set E → ℝ) :
    (fair E).E (fun z => hit (i ∈ z) * f z) = 1/2 * (fair E).E (fun z => f (insert i z)) := by
  let g (z : Set E) := hit (i ∈ z) * f z
  have point (z) : f (insert i z) = g z + g (flip i z) := by
    by_cases m : i ∈ z
    · simp [g,m,Set.insert_eq_of_mem m]
    · simp [g,m,force_eq m]
  rw [Dist.E_congr _ point,Dist.add,fair_flip]
  change (fair E).E g = _
  ring

theorem force_all (A : Finset E) (f : Set E → ℝ) :
    (fair E).E (fun z => hit ((↑A : Set E) ⊆ z) * f z) =
      (1/2 : ℝ)^A.card * (fair E).E (fun z => f (↑A ∪ z)) := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i A hi ih =>
    have eq (z : Set E) :
        hit ((↑(insert i A) : Set E) ⊆ z) * f z =
          hit (i ∈ z) * (hit ((↑A : Set E) ⊆ z) * f z) := by
      rw [coe_insert,Set.insert_subset_iff,hit_and,mul_assoc]
    rw [Dist.E_congr _ eq,force]
    have sub (z : Set E) : ((↑A : Set E) ⊆ insert i z) ↔ (↑A : Set E) ⊆ z := by
      refine ⟨fun h k hk => ?_,fun h => h.trans (Set.subset_insert ..)⟩
      exact (Set.mem_insert_iff.mp (h hk)).resolve_left fun e => hi (e ▸ hk)
    simp only [sub,ih (fun z => f (insert i z)),card_insert_of_notMem hi,
      pow_succ,coe_insert,Set.insert_union]
    ring

end TreeLaw.Cube
