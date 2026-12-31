module

import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
open Polynomial
#check coeff_sum
#check Polynomial.finsetSum_coeff
#check Finset.sum_ite_eq'
#check Finset.sum_ite_eq
#check Finset.sum_eq_single
#check Finset.sum_eq_single_of_mem
#check Multiset.rel_map
#check Multiset.Rel.mono
#check Multiset.rel_eq
#check Int.prime_two
#check UniqueFactorizationMonoid.factors_unique
#check Associated.of_eq
#check eq_of_monic_of_associated
#check mul_right_cancel₀
#check mul_left_cancel₀
#check Odd.mul
#check Odd.pow
example {n : ℤ} (h : Odd n) : ¬ (2 : ℤ) ∣ n := by
  rw [Int.odd_iff] at h
  omega
-- The reverse divisibility needs a non-unit hypothesis, since 1 divides 2.
example {n : ℕ} (h : Odd n) (hn : 1 < n) : ¬ n ∣ 2 := by
  intro hd
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  obtain ⟨k,hk⟩ := h
  omega
example {a b : ℤ} (h : Odd (a*b)) : Odd a := (Int.odd_mul.mp h).1
example {n : ℕ} (h : Odd n) : n ≠ 0 := by
  obtain ⟨k,hk⟩ := h
  omega
#check pow_right_strictMono₀
#check pow_right_injective₀
#check Int.odd_iff
#synth UniqueFactorizationMonoid ℤ[X]
#check leadingCoeff_prod
#check natDegree_multiset_prod_of_monic
#check Polynomial.monic_multiset_prod_of_monic
example (p q : ℤ[X]) : (p*q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  simp only [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul]
#check natDegree_mul
#check Polynomial.degree_le_iff_coeff_zero
