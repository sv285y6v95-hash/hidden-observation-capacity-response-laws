module

public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! Reconstruction from a finite coded law at retention 2/3.
A response with positive additive code j ≤ D occupies position D-j. The inverse
response sends a position to the sum of the child codes. The origin of the sum
can occur only at position zero. All masses have a common odd denominator L.
The definition of Consistent is the coefficient equation for independent children.
No irreducibility, distinctness of child labels, or degree data are supplied.
-/
@[expose] public section
noncomputable section
namespace TreeLaw
open Polynomial

structure Code where
  D : ℕ
  pos : 0 < D
  L : ℤ
  odd : Odd L
  decode : ℕ → ℕ
  isolated : ∀ i, decode i = 0 ↔ i = 0

abbrev Mass := ℕ → ℤ

namespace Code
variable (s : Code) (w : Mass)

lemma nz : s.L ≠ 0 := by
  have h := Int.odd_iff.mp s.odd
  omega

def factor : ℤ[X] := X ^ s.D +
    ∑ i ∈ Finset.range s.D, C (2 * (w i * s.L ^ (s.D - i - 1))) * X^i

theorem coefficient (i : ℕ) : (s.factor w).coeff i =
    (if i = s.D then 1 else 0) +
    if i < s.D then 2 * (w i * s.L ^ (s.D - i - 1)) else 0 := by
  simp only [factor,coeff_add,coeff_X_pow,finsetSum_coeff,coeff_C_mul_X_pow,
    Finset.sum_ite_eq,Finset.mem_range]

theorem deg : (s.factor w).natDegree = s.D := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coefficient,ite_eq_right (by omega),ite_eq_right (by omega),add_zero]
  · simp [coefficient]

theorem monic : (s.factor w).Monic := by
  change (s.factor w).coeff (s.factor w).natDegree = 1
  simp [deg,coefficient]

theorem eis (odd₀ : Odd (w 0)) : Irreducible (s.factor w) := by
  have e : (s.factor w).IsEisensteinAt (Ideal.span {(2 : ℤ)}) := by
    constructor
    · rw [Ideal.mem_span_singleton,(s.monic w).leadingCoeff]
      norm_num
    · intro i hi
      rw [deg] at hi
      rw [Ideal.mem_span_singleton,coefficient,ite_eq_right (by omega),ite_eq_left hi,zero_add]
      exact dvd_mul_right _ _
    · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,coefficient,
          ite_eq_right s.pos.ne,ite_eq_left s.pos,zero_add]
      have hh : Odd (w 0 * s.L ^ (s.D - 0 - 1)) := odd₀.mul s.odd.pow
      rw [Int.odd_iff] at hh
      rintro ⟨k,hk⟩
      rw [show (2:ℤ)^2=4 by norm_num] at hk
      omega
  exact e.irreducible ((Ideal.span_singleton_prime (by norm_num : (2:ℤ) ≠ 0)).mpr
    Int.prime_two) (s.monic w).isPrimitive (by rw [deg]; exact s.pos)

theorem read_factor {u v : Mass} (hu : ∀ i ≥ s.D, u i = 0) (hv : ∀ i ≥ s.D, v i = 0)
    (e : Associated (s.factor u) (s.factor v)) : u = v := by
  have f := eq_of_monic_of_associated (s.monic u) (s.monic v) e
  funext i
  by_cases small : i < s.D
  · have g := congrArg (fun p : ℤ[X] => p.coeff i) f
    simp only [s.coefficient,ite_eq_left small,add_right_inj] at g
    exact mul_right_cancel₀ (pow_ne_zero _ s.nz) (mul_left_cancel₀ (by norm_num : (2:ℤ) ≠ 0) g)
  · rw [hu i (by omega),hv i (by omega)]

def pull (n : ℕ) : ℤ :=
    ∑ i ∈ Finset.range s.D, if s.decode i = n then w i else 0

lemma pull_zero : s.pull w 0 = w 0 := by
  simp only [pull,s.isolated,Finset.sum_ite_eq',Finset.mem_range,ite_eq_left s.pos]

variable {α : Type}
def forest (xs : Multiset (α × Mass)) : ℤ[X] :=
    (xs.map (fun x => s.factor x.2)).prod

theorem top (xs : Multiset (α × Mass)) : (s.forest xs).coeff (xs.card * s.D) = 1 := by
  have m : (s.forest xs).Monic :=
    monic_multiset_prod_of_monic xs _ (fun x _ => s.monic x.2)
  have d : (s.forest xs).natDegree = xs.card * s.D := by
    induction xs using Multiset.induction_on with
    | empty => simp [forest]
    | cons x xs ih =>
      have t : (s.forest xs).Monic :=
        monic_multiset_prod_of_monic xs _ (fun x _ => s.monic x.2)
      rw [show s.forest (x ::ₘ xs) = s.factor x.2 * s.forest xs by simp [forest]]
      rw [natDegree_mul (s.monic _).ne_zero t.ne_zero,ih t,deg,Multiset.card_cons]
      ring
  rw [← d]
  exact m

structure Consistent (xs : Multiset (α × Mass)) : Prop where
  vanishes : ∀ i ≥ s.D, w i = 0
  law : ∀ i : ℕ, s.L * (s.forest xs).coeff i =
    if i ≤ xs.card * s.D then
      3 ^ xs.card * s.L ^ (xs.card * s.D - i) * s.pull w (xs.card * s.D - i)
    else 0

variable {s w} {xs : Multiset (α × Mass)}
lemma Consistent.origin (h : s.Consistent w xs) : 3 ^ xs.card * w 0 = s.L := by
  simpa only [top,ite_eq_left le_rfl,Nat.sub_self,pow_zero,mul_one,pull_zero] using
    (h.law (xs.card*s.D)).symm

lemma Consistent.odd_mass (h : s.Consistent w xs) : Odd (w 0) := by
  have o : Odd (3^xs.card * w 0) := h.origin.symm ▸ s.odd
  have p : Odd ((3:ℤ)^xs.card) := (by decide : Odd (3:ℤ)).pow
  rw [Int.odd_iff,Int.mul_emod,Int.odd_iff.mp p,one_mul,Int.emod_emod] at o
  exact Int.odd_iff.mpr o

theorem same_forest {β : Type} {ys : Multiset (β × Mass)}
    (h : s.Consistent w xs) (g : s.Consistent w ys) :
    s.forest xs = s.forest ys := by
  have wn : w 0 ≠ 0 := by have hh := Int.odd_iff.mp h.odd_mass; omega
  have d : xs.card = ys.card := (pow_right_strictMono₀ (by norm_num : (1 : ℤ) < 3)).injective
    (mul_right_cancel₀ wn (h.origin.trans g.origin.symm))
  ext i
  exact mul_left_cancel₀ s.nz (by rw [h.law,g.law,d])

end Code

/-- An unordered finite rooted tree of height strictly less than h.
The parameter h is an upper bound, not an extra observation. -/
def Shape : ℕ → Type
  | 0 => Empty
  | h+1 => Multiset (Shape h)

def HasLaw (s : Code) : (h : ℕ) → Shape h → Mass → Prop
  | 0, _, _ => False
  | h+1, t, w =>
    ∃ xs : Multiset (Shape h × Mass), xs.map Prod.fst = t ∧ s.Consistent w xs ∧
      ∀ x ∈ xs, HasLaw s h x.1 x.2

lemma HasLaw.data {s : Code} {h : ℕ} {t : Shape h} {w : Mass}
    (v : HasLaw s h t w) : (∀ i ≥ s.D, w i = 0) ∧ Irreducible (s.factor w) := by
  cases h with
  | zero => simp [HasLaw] at v
  | succ h =>
    rw [HasLaw] at v
    obtain ⟨_,_,c,_⟩ := v
    exact ⟨c.vanishes,s.eis w c.odd_mass⟩

theorem reconstruct {s : Code} {h : ℕ} {t u : Shape h} {w : Mass}
    (v : HasLaw s h t w) (v' : HasLaw s h u w) : t = u := by
  induction h generalizing w with
  | zero => simp [HasLaw] at v
  | succ h ih =>
    rw [HasLaw] at v v'
    obtain ⟨xs,ht,c,H⟩ := v
    obtain ⟨ys,hu,d,G⟩ := v'
    rw [← ht,← hu]
    have eq := Code.same_forest c d
    unfold Code.forest at eq
    have rel := UniqueFactorizationMonoid.factors_unique (h := Associated.of_eq eq)
      (by intro z hz
          obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hz
          exact (H x hx).data.2)
      (by intro z hz
          obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hz
          exact (G y hy).data.2)
    rw [Multiset.rel_map] at rel
    apply Multiset.rel_eq.mp
    rw [Multiset.rel_map]
    apply rel.mono
    intro x hx y hy assoc
    have same := s.read_factor (H x hx).data.1 (G y hy).data.1 assoc
    exact ih (H x hx) (same.symm ▸ G y hy)

end TreeLaw
