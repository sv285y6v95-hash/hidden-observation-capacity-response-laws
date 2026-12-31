import Rotor.Matching
/-! The hypotheses at the graph interface are the eight absorption rows.
    This file proves the exact integer cone, the order formula and the
    simultaneity of the canonical schedule at every initial segment. -/
namespace Rotor.Schedule
structure Depth where
  a : Nat
  b : Nat
  c : Nat
  e : Nat
  h : Nat
  g : Nat
  q : Nat
  deriving DecidableEq, Repr

structure Plan where
  mat : Nat
  ind : Nat
  det : Nat
  cov : Nat
  u : Nat
  j : Nat
  z : Nat
  p : Nat
  deriving DecidableEq, Repr

def valid (d : Depth) : Prop :=
  d.h ≤ d.a ∧ d.h ≤ d.b ∧ d.h ≤ d.e ∧ d.g ≤ d.a ∧ d.q ≤ d.h ∧ d.q ≤ d.g

def total (w : Plan) : Depth :=
  ⟨w.mat+w.u+w.j+w.z+w.p, w.ind+w.u+w.j+w.z, w.det,
   w.cov+w.u+w.j+w.z, w.u+w.j+w.z, w.u+w.j+w.p, w.u⟩

def plan (d : Depth) : Plan :=
  ⟨d.a-max d.h d.g, d.b-d.h, d.c, d.e-d.h, d.q, min d.h d.g-d.q,
    d.h-min d.h d.g, d.g-min d.h d.g⟩

theorem necessary (w : Plan) : valid (total w) := by
  simp only [valid,total]; omega

theorem sufficient (d : Depth) (h : valid d) : total (plan d) = d := by
  rcases d with ⟨a,b,c,e,h₀,g,q⟩
  simp only [valid,total,plan,Depth.mk.injEq] at *
  by_cases H : h₀ ≤ g <;> simp [Nat.min_def,Nat.max_def,H] <;> omega

theorem exact_cone (d : Depth) : (∃ w, total w = d) ↔ valid d := by
  constructor
  · rintro ⟨w,rfl⟩
    exact necessary w
  · exact fun h => ⟨_,sufficient d h⟩

def size (w : Plan) : Nat :=
  11+15*w.mat+8*w.ind+14*w.det+12*w.cov+40*w.u+72*w.j+52*w.z+44*w.p

def oldSize (w : Plan) : Nat :=
  11+15*w.mat+8*w.ind+14*w.det+12*w.cov+48*w.u+176*w.j+60*w.z+52*w.p

theorem saving (w : Plan) :
    oldSize w = size w + 8*(w.u+w.z+w.p) + 104*w.j := by
  unfold oldSize size; omega

/-- Optimal within the eight available letter types, even without the
    requirement that all rows use the same initial rounds. -/
theorem minimal_plan (d : Depth) (w : Plan) (hw : total w = d) :
    size (plan d) ≤ size w := by
  subst d
  simp only [size,plan,total]
  omega

def tick (r x : Nat) := if r < x then 1 else 0
def active (d : Depth) (r : Nat) : Depth :=
  ⟨tick r d.a, tick r d.b, tick r d.c, tick r d.e,
    tick r d.h, tick r d.g, tick r d.q⟩

theorem tick_mono (r x y : Nat) (h : x ≤ y) : tick r x ≤ tick r y := by
  unfold tick
  split <;> split <;> omega

theorem active_valid (d : Depth) (r : Nat) (h : valid d) : valid (active d r) :=
  ⟨tick_mono _ _ _ h.1, tick_mono _ _ _ h.2.1,
    tick_mono _ _ _ h.2.2.1, tick_mono _ _ _ h.2.2.2.1,
    tick_mono _ _ _ h.2.2.2.2.1, tick_mono _ _ _ h.2.2.2.2.2⟩

/-- Every required coordinate gets exactly one target in this round. -/
theorem simultaneous (d : Depth) (r : Nat) (h : valid d) :
    total (plan (active d r)) = active d r :=
  sufficient _ (active_valid d r h)

/-- The first clean round works for any row with depth exceeding |hits|. -/
theorem clean_round (hits : List Nat) :
    ∃ i, i ≤ hits.length ∧ i ∉ hits := by
  apply Classical.byContradiction; intro h
  have sub : List.range (hits.length+1) ⊆ hits := by
    intro x hx
    apply Classical.byContradiction; intro hn
    have hv := List.mem_range.mp hx
    exact h ⟨x,by omega,hn⟩
  have hlen := List.nodup_range.length_le_of_subset sub
  rw [List.length_range] at hlen
  omega

theorem early (hits : List Nat) :
    ∃ i, i ∉ hits ∧ ∀ d : Nat, hits.length < d → tick i d = 1 := by
  obtain ⟨i,hi,hno⟩ := clean_round hits
  exact ⟨i,hno,fun _ hd => ite_eq_left (by omega)⟩

open Matching
def central (d : Depth) (r : Nat) : List Gate :=
  if r < min d.h d.g then
    if r < d.q then [.u] else [.j]
  else if r < d.h then [.u]
  else if r < d.g then [.p]
  else []

def stages (d : Depth) (extra : Nat → Nat) (r : Nat) : Nat → List Gate
| 0 => []
| n+1 => central d r ++ List.replicate (extra r) .reset ++ stages d extra (r+1) n

theorem only_rep (n : Nat) (w : List Gate) (h : Only w) :
    Only (List.replicate n Gate.reset ++ w) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [List.replicate_succ, List.cons_append]; exact ih

theorem legal_rep (n : Nat) (w : List Gate) (h : Legal w) :
    Legal (List.replicate n Gate.reset ++ w) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [List.replicate_succ, List.cons_append]; exact ih

theorem only_tail (d : Depth) (extra : Nat → Nat) (r n : Nat) (h : d.h ≤ r) :
    Only (stages d extra r n) := by
  induction n generalizing r with
  | zero => exact True.intro
  | succ n ih =>
    have t := only_rep (extra r) _ (ih (r+1) (by omega))
    rw [stages, List.append_assoc]
    simp only [central, ite_eq_right (show ¬r < min d.h d.g by omega), ite_eq_right (show ¬r < d.h by omega)]
    split <;> exact t

theorem legal_stages (d : Depth) (extra : Nat → Nat) (r n : Nat) :
    Legal (stages d extra r n) := by
  induction n generalizing r with
  | zero => exact True.intro
  | succ n ih =>
    have t := legal_rep (extra r) _ (ih (r+1))
    rw [stages,List.append_assoc]
    unfold central
    split
    · split <;> exact t
    · split
      · exact t
      · split
        · exact only_rep (extra r) _ (only_tail d extra (r+1) n (by omega))
        · exact t

theorem matching_all_schedules (d : Depth) (extra : Nat → Nat) (n : Nat) :
    Matching.total (eval (stages d extra 0 n)) ≠ 0 :=
  nonvanishing _ (legal_stages d extra 0 n)
end Rotor.Schedule
