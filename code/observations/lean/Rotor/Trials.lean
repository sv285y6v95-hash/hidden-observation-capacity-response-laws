import Std
/-! Exact counting form of the batch bounds.
    An elementary channel has a hidden atoms and b exposed atoms of equal mass.
    Arbitrary rational probabilities are obtained by clearing denominators. -/
namespace Rotor.Trials

def totalWeight (a b : Nat) (f : Nat → Nat) : Nat → Nat
| 0 => f 0
| m+1 => b * totalWeight a b f m + a * totalWeight a b (fun k => f (k+1)) m

def pass (r k : Nat) : Nat := if k ≤ r then 1 else 0

def learn (a b m r : Nat) := totalWeight a b (pass r) m

theorem monotone (a b m : Nat) (f g : Nat → Nat) (h : ∀ k ≤ m, f k ≤ g k) :
    totalWeight a b f m ≤ totalWeight a b g m := by
  induction m generalizing f g with
  | zero => exact h 0 (Nat.le_refl _)
  | succ n ih =>
    rw [totalWeight,totalWeight]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih _ _ (by intro k h'; exact h k (by omega))))
      (Nat.mul_le_mul_left _ (ih _ _ (by intro k h'; exact h (k+1) (by omega))))

theorem rescale (a b m c : Nat) (f : Nat → Nat) :
    totalWeight a b (fun k => c*f k) m = c*totalWeight a b f m := by
  induction m generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [totalWeight,totalWeight,ih,ih (fun k => f (k+1))]
    grind

theorem full_weight (a b m : Nat) :
    totalWeight a b (fun _ => 1) m = (a+b)^m := by
  induction m with
  | zero => simp [totalWeight]
  | succ n ih => rw [totalWeight,ih,Nat.pow_succ]; grind

theorem beyond (a b m r : Nat) (h : m ≤ r) :
    learn a b m r = (a+b)^m := by
  rw [← full_weight]
  apply Nat.le_antisymm
  · apply monotone; intro i hi; unfold pass; split <;> omega
  · apply monotone; intro i hi; simp [pass,show i ≤ r by omega]

theorem no_reveal (a b m : Nat) : learn a b m 0 = b^m := by
  induction m with
  | zero => simp [learn,totalWeight,pass]
  | succ n ih =>
    unfold learn at *
    rw [totalWeight,ih,Nat.pow_succ]
    have z : totalWeight a b (fun k => pass 0 (k+1)) n = 0 := by
      have h := rescale a b n 0 (fun _ => 1)
      simpa [pass] using h
    rw [z]; grind

theorem weighted_sum (a b n : Nat) :
    totalWeight a b (fun j => 2^(n-j)) n = (2*b+a)^n := by
  induction n with
  | zero => simp [totalWeight]
  | succ n ih =>
    rw [totalWeight,Nat.pow_succ]
    have t : totalWeight a b (fun j => 2^(n+1-j)) n = 2*(2*b+a)^n := by
      rw [← ih,← rescale]
      have h (k : Nat) (hk : k ≤ n) : 2^(n+1-k) = 2*2^(n-k) := by
        rw [show n+1-k=n-k+1 by omega,Nat.pow_succ,Nat.mul_comm]
      apply Nat.le_antisymm
      · apply monotone; intro i hi; exact Nat.le_of_eq (h i hi)
      · apply monotone; intro i hi; exact Nat.le_of_eq (h i hi).symm
    simp only [t,Nat.add_sub_add_right,ih]
    grind

/-- Clearing denominators gives the lower-tail estimate 2^r (1-p/2)^m. -/
theorem tail (a b m r : Nat) :
    2^m*learn a b m r ≤ 2^r*(2*b+a)^m := by
  unfold learn
  rw [← weighted_sum,← rescale,← rescale]
  apply monotone
  intro k hk
  unfold pass
  split
  · rw [Nat.mul_one,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · simp

theorem adaptive_restarts (N F : Nat) (_h : F ≤ N) (Q : Nat) :
    (N-F)^Q + (N^Q - (N-F)^Q) = N^Q := by
  have p : (N-F)^Q ≤ N^Q := Nat.pow_le_pow_left (Nat.sub_le ..) _
  omega

end Rotor.Trials
