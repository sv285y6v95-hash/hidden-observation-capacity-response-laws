module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
public import TreeLaw.Experiment
/-! A common finite integer grid, constructed from actual child trials. -/
@[expose] public section
noncomputable section
namespace TreeLaw.Trials
open Polynomial
variable (s : Code)

def idx (x : ℚ) := ⌊s.D*x⌋₊
def val (j : ℕ) : ℚ := (j:ℚ)/s.D
def Grid (b : ℕ) (m : Bag) : Prop :=
  ∀ x ∈ m, (idx s x : ℚ) = (s.D:ℚ)*x ∧ idx s x ≤ b

lemma denpos : 0 < (s.D:ℚ) := by exact_mod_cast s.pos

lemma value_iff {x : ℚ} {j : ℕ} (h : (idx s x:ℚ) = s.D*x) :
    val s j = x ↔ j = idx s x := by
  rw [val,div_eq_iff (denpos s).ne',mul_comm x,← h,Nat.cast_inj]

lemma idx_pos {x : ℚ} (h : (idx s x:ℚ) = s.D*x) (hx : 0 < x) : 0 < idx s x := by
  have g : (0:ℚ) < idx s x := by rw [h]; exact mul_pos (denpos s) hx
  exact_mod_cast g

lemma idx_add {x y : ℚ} (h : (idx s x:ℚ) = s.D*x) (k : (idx s y:ℚ) = s.D*y) :
    idx s (x+y) = idx s x + idx s y := by
  have e : (s.D:ℚ)*(x+y) = ((idx s x + idx s y : ℕ):ℚ) := by
    rw [mul_add,Nat.cast_add,h,k]
  exact (show ⌊s.D*(x+y)⌋₊ = _ from by rw [e,Nat.floor_natCast])

def Fit (m : Bag) := Valid m ∧ Grid s s.D m ∧ (m.card:ℤ) ∣ s.L

lemma cast_odd {n : ℕ} (hn : Odd n) : Odd (n:ℤ) := by
  obtain ⟨k,e⟩ := hn
  exact ⟨k,by rw [e]; push_cast; rfl⟩

theorem choose_code (xs : List Bag) (h : ∀ m ∈ xs, Valid m) :
    ∃ c : Code, ∀ m ∈ xs, Fit c m := by
  let all : Bag := (xs : Multiset Bag).join
  let D := (all.map Rat.den).prod
  have pos : 0 < D := by
    apply Multiset.prod_pos
    intro a ha
    obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp ha
    exact x.den_pos
  let c : Code := ⟨D,pos,mass xs,cast_odd (mass_odd h),id,by simp⟩
  refine ⟨c,?_⟩
  intro m hm
  refine ⟨h m hm, ?_,Int.natCast_dvd_natCast.mpr (List.dvd_prod
    (List.mem_map.mpr ⟨m,hm,rfl⟩))⟩
  intro x hx
  have hx' := (h m hm).support x hx
  have he : x ∈ all := Multiset.mem_join.mpr ⟨m,Multiset.mem_coe.mpr hm,hx⟩
  have hd : x.den ∣ D := Multiset.dvd_prod (Multiset.mem_map.mpr ⟨x,he,rfl⟩)
  obtain ⟨k,hk⟩ := hd
  have hnum : (x.num.toNat:ℚ) = x.num := by
    rw [←Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx'.1.le)]
  have hg : (D:ℚ)*x = ((k*x.num.toNat:ℕ):ℚ) := by
    rw [hk,Nat.cast_mul,Nat.cast_mul,hnum,← Rat.den_mul_eq_num]
    ring
  change (⌊(D:ℚ)*x⌋₊ : ℚ) = (D:ℚ)*x ∧ ⌊(D:ℚ)*x⌋₊ ≤ D
  have hle := mul_le_mul_of_nonneg_left hx'.2 (Nat.cast_nonneg D)
  rw [hg,mul_one] at hle
  rw [hg,Nat.floor_natCast]
  exact ⟨rfl,by exact_mod_cast hle⟩

def rescale (m : Bag) : ℤ := s.L / (m.card:ℤ)
def weights (m : Bag) (i : ℕ) : ℤ :=
  if i < s.D then rescale s m * m.count (val s (s.D-i)) else 0

lemma scaling {m : Bag} (h : Fit s m) : (m.card:ℤ) * rescale s m = s.L :=
  Int.mul_ediv_cancel' h.2.2

theorem child_irreducible {m : Bag} (h : Fit s m) : Irreducible (s.factor (weights s m)) := by
  have odd := s.odd
  rw [← scaling s h,Int.odd_mul] at odd
  apply Code.eis
  rw [weights,ite_eq_left s.pos,Nat.sub_zero,val,div_self (denpos s).ne']
  exact odd.2.mul (cast_odd h.1.isolated)

lemma scaled_at {m n : Bag} (h : Fit s m) (eq : weights s m = weights s n)
    (x : ℚ) (hx : x ∈ m) : rescale s m * m.count x = rescale s n * n.count x := by
  have g := h.2.1 x hx
  have pos := idx_pos s g.1 (h.1.support x hx).1
  have hi : s.D - idx s x < s.D := by have := s.pos; omega
  have e := congrFun eq (s.D-idx s x)
  simpa only [weights,ite_eq_left hi,Nat.sub_sub_self g.2,
    (value_iff s g.1).mpr rfl] using e

theorem recover_child {m n : Bag} (h : Fit s m) (k : Fit s n)
    (e : Associated (s.factor (weights s m)) (s.factor (weights s n))) : Equal m n := by
  have eq := s.read_factor (u := weights s m) (v := weights s n)
    (fun i hi => by simp [weights,hi.not_gt])
    (fun i hi => by simp [weights,hi.not_gt]) e
  apply Multiset.ext.mpr
  intro x
  rw [Multiset.count_nsmul,Multiset.count_nsmul]
  have sc : rescale s m * (m.count x:ℤ) = rescale s n * (n.count x:ℤ) := by
    by_cases a : x ∈ m
    · exact scaled_at s h eq x a
    by_cases b : x ∈ n
    · exact (scaled_at s k eq.symm x b).symm
    simp [Multiset.count_eq_zero.mpr a,Multiset.count_eq_zero.mpr b]
  have H : s.L * ((n.card:ℤ) * m.count x) = s.L * ((m.card:ℤ) * n.count x) := by
    calc
      _ = (m.card:ℤ) * n.card * (rescale s m * m.count x) := by rw [←scaling s h]; ring
      _ = (m.card:ℤ) * n.card * (rescale s n * n.count x) := by rw [sc]
      _ = _ := by rw [←scaling s k]; ring
  exact_mod_cast mul_left_cancel₀ s.nz H

end TreeLaw.Trials
