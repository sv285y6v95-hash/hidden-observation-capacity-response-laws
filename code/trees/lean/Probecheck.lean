module

import TreeLaw.Probes
import TreeLaw.Inverse
import Mathlib.Data.Nat.Fib.Basic
#check Finset.exists_max_image
#check Finset.sum_eq_single_of_mem
#check Nat.Coprime.dvd_of_dvd_mul_left
#check Nat.Coprime.dvd_of_dvd_mul_right
#check Nat.dvd_sub
#check Nat.mul_lt_mul_of_pos_left
#check Nat.fib_pos
#check Nat.fib_add_two
-- The decoder uses consecutive indices. F₃ = 2 and F₆ = 8 rule out pairwise coprimality.
#check Nat.fib_coprime_fib_succ
#check TreeLaw.Probes.path_peak
example : ¬ Nat.Coprime (Nat.fib 3) (Nat.fib 6) := by decide
#check Nat.eq_of_mul_eq_mul_left
#check Nat.eq_of_mul_eq_mul_right
#check Nat.dvd_of_mod_eq_zero
