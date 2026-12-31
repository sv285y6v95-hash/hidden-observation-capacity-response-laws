module

import Mathlib.Data.List.Prime
import TreeLaw.Inverse
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open Polynomial
#check X_dvd_iff
#check X_pow_dvd_iff
#check coeff_X_pow_mul
#check coeff_X_pow_mul'
#check coeff_X_mul_zero
example (p q : ℤ[X]) : (p*q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  simp only [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul]
#check coeff_sub
#check coeff_X_pow_self
#check Polynomial.coeff_X_pow
#check Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
#check Polynomial.natDegree_le_iff_degree_le
#check Polynomial.natDegree_le_iff_coeff_eq_zero
#check Polynomial.IsEisensteinAt.mk
#check Polynomial.IsWeaklyEisensteinAt.mk
#check Polynomial.Monic.isPrimitive
example {p : ℤ[X]} (h : Irreducible p) : Prime p := h.prime
example {p q : ℤ[X]} (hp : p.Monic) (hq : q.Monic) : Associated p q ↔ p = q :=
  ⟨Polynomial.eq_of_monic_of_associated hp hq, Associated.of_eq⟩
#check Polynomial.eq_of_monic_of_dvd_of_natDegree_le
example (p : ℤ[X]) : Prime p ↔ Irreducible p := irreducible_iff_prime.symm
#check Ideal.span_singleton_prime
#check Ideal.span_singleton_pow
#check Ideal.mem_span_singleton
#check Nat.prime_two
#check Int.prime_two
#check irreducible_iff_prime
example {p : ℤ[X]} (hp : Prime p) (s : Multiset ℤ[X]) :
    p ∣ s.prod ↔ ∃ a ∈ s, p ∣ a := by
  refine ⟨hp.exists_mem_multiset_dvd, ?_⟩
  rintro ⟨a, ha, h⟩
  exact dvd_trans h (Multiset.dvd_prod ha)
#check Prime.dvd_prod_iff
#check Multiset.prod_map_mul
#check Multiset.prod_map_prod
#check Multiset.map_erase_of_mem
#check Multiset.exists_cons_of_mem
#check Multiset.induction_on
-- Products determine factors up to associates under the irreducibility hypotheses.
#check UniqueFactorizationMonoid.factors_unique
#check TreeLaw.Code.same_forest
#check Nat.le_self_pow
#check Nat.lt_two_pow_self
