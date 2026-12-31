module

import TreeLaw.Experiment
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
open Multiset Polynomial
#check Multiset.bind_singleton
#check Multiset.replicate_succ
#check Multiset.sum_replicate
#check Multiset.add_bind
#check Multiset.bind_map
#check Multiset.map_nsmul
#check Multiset.cons_bind
#check Multiset.map_id'
#check Multiset.prod_pos
#check Multiset.dvd_prod
#check Multiset.count_cons
#check Multiset.count_replicate
#check Multiset.mem_replicate
#check Multiset.prod_cons
#check Multiset.prod_coe
#check Nat.floor_natCast
#check Nat.floor_ofNat
#check Int.cast_natCast
#check Int.cast_ofNat
#check Int.toNat_of_nonneg
#check Nat.cast_prod
#check Nat.cast_multiset_prod
#check Int.mul_ediv_cancel'
#check Int.mul_ediv_cancel
#check Int.mul_ediv_cancel_of_dvd
#check Int.odd_iff
example {a b : ℤ} (h : Odd (a * b)) : Odd b := (Int.odd_mul.mp h).2
example {a b : ℤ} (h : Odd (a * b)) : Odd a := (Int.odd_mul.mp h).1
example {a b : ℕ} (h : Odd (a * b)) : Odd a ∧ Odd b := Nat.odd_mul.mp h
#check Int.odd_mul
#check Nat.odd_mul
example (n : ℤ) : Odd n ↔ ¬Even n := Int.not_even_iff_odd.symm
#check Int.natCast_dvd_natCast
#check Int.ofNat_dvd
example (n : ℕ) : (n : ℤ[X]) = C (n : ℤ) := by simp
#check Polynomial.C_eq_natCast
#check Multiset.map_coe
#check IsOrderedRing
#synth IsStrictOrderedRing ℕ

namespace GridCheck
variable {α β : Type}

theorem nsmul_bind (s : Multiset α) (f : α → Multiset β) (n : ℕ) :
    (n • s).bind f = n • (s.bind f) := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, Multiset.add_bind, ih, succ_nsmul]

theorem replicate_bind (a : α) (f : α → Multiset β) (n : ℕ) :
    (Multiset.replicate n a).bind f = n • f a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Multiset.replicate_succ, Multiset.cons_bind, ih, succ_nsmul, add_comm]

theorem bind_replicate (s : Multiset α) (f : α → β) (n : ℕ) :
    (s.bind fun a => Multiset.replicate n (f a)) = n • s.map f := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.cons_bind, ih, Multiset.map_cons, ← Multiset.singleton_add, smul_add]
    have one := replicate_bind a (fun x => ({f x} : Multiset β)) n
    rw [Multiset.bind_singleton, Multiset.map_replicate] at one
    rw [one]
end GridCheck
