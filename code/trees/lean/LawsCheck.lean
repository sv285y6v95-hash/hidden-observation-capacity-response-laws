module

import TreeLaw.Inverse
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
open Multiset Polynomial
#check Multiset.count_nsmul
#check Multiset.nsmul_count
example {α β : Type} (f : α → β) (n : ℕ) (s : Multiset α) :
    n • s.map f = (n • s).map f := (Multiset.map_nsmul f n s).symm
#check Multiset.map_nsmul
example {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β)
    (hf : Function.Injective f) (s : Multiset α) (x : α) :
    (s.map f).count (f x) = s.count x := Multiset.count_map_eq_count' f s hf x
#check Multiset.count_map_eq_count
#check Multiset.count_map
#check Multiset.count_map_eq_count'
#check Multiset.count_bind
#check Multiset.count_add
#check Multiset.count_replicate
#check Multiset.count_replicate_self
#check Multiset.count_eq_zero
#check Multiset.count_eq_zero_of_notMem
#check Multiset.map_replicate
#check Multiset.map_const'
#check Multiset.card_bind
#check Multiset.sum_replicate
example (a : ℤ) (s : Multiset ℤ) : a * s.sum = (s.map (a * ·)).sum := by
  simpa using (Multiset.sum_map_mul_left (a := a) (s := s) (f := id)).symm
#check Multiset.sum_map_mul_left
#check Multiset.sum_map_mul_right
#check Multiset.mem_nsmul
#check Multiset.sum_nsmul
#check Multiset.ext
#check Multiset.mem_map
#check Multiset.map_congr
example {α β : Type} (s : Multiset α) {f g : α → β} (h : ∀ x ∈ s, f x = g x) :
    s.map f = s.map g := Multiset.map_congr rfl h
#check Multiset.map_bind
#check Multiset.sum_add
#check Multiset.cons_bind
#check Multiset.sum_bind
#check Multiset.count_eq_card_filter_eq
#check Multiset.map_injective
#check Multiset.prod_map_mul
#check Multiset.prod_map_add
example {α M : Type} [CommMonoid M] (s : Multiset α) (a : M) :
    (s.map fun _ => a).prod = a ^ s.card := by
  rw [Multiset.map_const', Multiset.prod_replicate]
#check List.prod_map_mul
#check List.dvd_prod
#check Nat.floor_natCast
#check Rat.mul_den_eq_num
#check Rat.den_mul_eq_num
#check Rat.num_nonneg
#check Rat.den_pos
#check Rat.cast_mul
#check Int.ofNat_ne_zero
example {n : ℤ} (h : Odd n) : n ≠ 0 := by
  rw [Int.odd_iff] at h
  omega
#check Eq.mpr
