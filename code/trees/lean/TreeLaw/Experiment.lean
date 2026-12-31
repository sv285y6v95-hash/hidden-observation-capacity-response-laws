module

public import TreeLaw.Inverse
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Data.Multiset.Replicate
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
/-!
A bag lists outcomes of equiprobable trials, with repetitions.
In a step, every branch trial has three continuations. One removes the child,
two retain it. The root response is the reciprocal of one plus the sum
of the retained children's responses. No probabilities are rounded.
-/
@[expose] public section
noncomputable section
namespace TreeLaw.Trials
abbrev Bag := Multiset ℚ
def Equal (a b : Bag) : Prop := b.card • a = a.card • b

def cross (m n : Bag) : Bag := m.bind fun x => n.map (x+·)
def step (m n : Bag) : Bag := m.card • n + cross m n + cross m n
def forest : List Bag → Bag
  | [] => {0}
  | m :: xs => step m (forest xs)
def response (x : ℚ) := (1+x)⁻¹
def observe (xs : List Bag) := (forest xs).map response
def mass (xs : List Bag) := (xs.map Multiset.card).prod

structure Valid (m : Bag) : Prop where
  support : ∀ x ∈ m, 0 < x ∧ x ≤ 1
  odd : Odd m.card
  isolated : Odd (m.count 1)

lemma odd_positive {n : ℕ} (u : Odd n) : 0 < n := by
  obtain ⟨k,h⟩ := u
  omega

lemma injective : Function.Injective response := by
  intro a b h
  unfold response at h
  exact add_left_cancel (inv_injective h)

theorem recover_sum {xs ys : List Bag} (e : Equal (observe xs) (observe ys)) :
    Equal (forest xs) (forest ys) := by
  unfold Equal observe at e
  rw [Multiset.card_map, Multiset.card_map, ← Multiset.map_nsmul, ← Multiset.map_nsmul] at e
  exact Multiset.map_injective injective e

lemma cross_card (m n : Bag) : (cross m n).card = m.card*n.card := by
  simp [cross,Multiset.card_bind,Multiset.map_const']

lemma forest_card (xs : List Bag) : (forest xs).card = 3^xs.length * mass xs := by
  induction xs with
  | nil => simp [forest,mass]
  | cons m xs ih =>
    simp only [forest,step,Multiset.card_add,Multiset.card_nsmul,cross_card,ih,
      show mass (m::xs)=m.card*mass xs by simp [mass],List.length_cons,pow_succ]
    ring

lemma mass_odd {xs : List Bag} (ok : ∀ m ∈ xs, Valid m) : Odd (mass xs) := by
  induction xs with
  | nil => exact ⟨0,rfl⟩
  | cons m xs ih =>
    rw [show mass (m::xs)=m.card*mass xs by simp [mass]]
    exact (ok _ (by simp)).odd.mul (ih fun t ht => ok t (by simp [ht]))

lemma forest_nonneg {xs : List Bag} (ok : ∀ m ∈ xs, Valid m) : ∀ y ∈ forest xs, 0 ≤ y := by
  induction xs with
  | nil => simp [forest]
  | cons m xs ih =>
    have hv := ok m (by simp)
    specialize ih (fun t ht => ok t (by simp [ht]))
    have h : ∀ z ∈ cross m (forest xs), 0 < z := by
      intro z hz
      obtain ⟨x,hx,hz⟩ := Multiset.mem_bind.mp hz
      obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hz
      exact add_pos_of_pos_of_nonneg (hv.support x hx).1 (ih y hy)
    intro y hy
    simp only [forest,step,Multiset.mem_add,Multiset.mem_nsmul] at hy
    rcases hy with ((hy|hy)|hy)
    · exact ih y hy.2
    · exact (h y hy).le
    · exact (h y hy).le

lemma origin {xs : List Bag} (ok : ∀ m ∈ xs, Valid m) :
    (forest xs).count 0 = mass xs := by
  induction xs with
  | nil => simp [forest,mass]
  | cons m xs ih =>
    have hv := ok m (by simp)
    have ht : ∀ t ∈ xs, Valid t := fun t ht => ok t (by simp [ht])
    have hn : 0 ∉ cross m (forest xs) := by
      intro h
      obtain ⟨x,hx,hz⟩ := Multiset.mem_bind.mp h
      obtain ⟨y,hy,e⟩ := Multiset.mem_map.mp hz
      exact (add_pos_of_pos_of_nonneg (hv.support x hx).1 (forest_nonneg ht y hy)).ne' e
    simp only [forest,step,Multiset.count_add,Multiset.count_nsmul,ih ht,
      Multiset.count_eq_zero.mpr hn,add_zero]
    simp [mass]

theorem valid_observe {xs : List Bag} (ok : ∀ m ∈ xs, Valid m) : Valid (observe xs) := by
  constructor
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hy
    have hx0 := forest_nonneg ok x hx
    unfold response
    exact ⟨by positivity,inv_le_one_of_one_le₀ (le_add_of_nonneg_right hx0)⟩
  · rw [observe,Multiset.card_map,forest_card]
    exact (show Odd (3:ℕ) from ⟨1,rfl⟩).pow.mul (mass_odd ok)
  · rw [show (1:ℚ) = response 0 by simp [response],observe]
    rw [Multiset.count_map_eq_count' response _ injective,origin ok]
    exact mass_odd ok

theorem degree_seen {xs ys : List Bag} (a : ∀ m ∈ xs, Valid m) (b : ∀ m ∈ ys, Valid m)
    (e : Equal (forest xs) (forest ys)) : xs.length = ys.length := by
  have h := congrArg (Multiset.count (0:ℚ)) e
  simp only [Multiset.count_nsmul,origin a,origin b,forest_card] at h
  have hh : 3^xs.length * (mass xs * mass ys) = 3^ys.length * (mass xs * mass ys) := by
    rw [mul_comm (mass xs), ← mul_assoc,← mul_assoc, mul_right_comm _ (mass ys)]
    exact h.symm
  exact (pow_right_strictMono₀ (by decide : 1 < (3:ℕ))).injective
    (mul_right_cancel₀ (Nat.ne_of_gt (odd_positive ((mass_odd a).mul (mass_odd b)))) hh)

def Plant : ℕ → Type
  | 0 => Empty
  | h+1 => List (Plant h)

def shape : {h : ℕ} → Plant h → Shape h
  | 0, t => nomatch (show Empty from t)
  | h+1, t => ((List.map (@shape h) (show List (Plant h) from t)) : Multiset (Shape h))

def run : {h : ℕ} → Plant h → Bag
  | 0, t => nomatch (show Empty from t)
  | h+1, t => observe (List.map (@run h) (show List (Plant h) from t))

theorem valid_run {h : ℕ} (t : Plant h) : Valid (run t) := by
  induction h with
  | zero => exact (show Empty from t).elim
  | succ h ih =>
    rw [run]
    apply valid_observe
    intro m hm
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hm
    exact ih v

end TreeLaw.Trials
