import Rotor.Trials
/-!
Exact finite transcript counts for the parity experiment. The theorem is
stated with integer multiplicities, so it does not hide a normalization
or a probabilistic independence assumption.
-/
namespace Rotor.ParityTV

def total (a b m : Nat) := (a+b)^m
def hidden (a b m r : Nat) := Rotor.Trials.learn a b m r
def revealed (a b m r : Nat) := total a b m - hidden a b m r

theorem hidden_le_total (a b m r : Nat) :
    hidden a b m r ≤ total a b m := by
  unfold hidden total
  rw [← Rotor.Trials.full_weight]
  apply Rotor.Trials.monotone
  intro k hk
  unfold Rotor.Trials.pass
  split <;> omega

theorem revealed_nonneg (a b m r : Nat) :
    0 ≤ revealed a b m r := Nat.zero_le _

theorem hidden_plus_revealed (a b m r : Nat) :
    hidden a b m r + revealed a b m r = total a b m := by
  unfold revealed
  exact Nat.add_sub_of_le (hidden_le_total a b m r)

theorem batches_total (a b m B : Nat) :
    total a b m ^ B = ((a+b)^m)^B := rfl

theorem batches_hidden (a b m r B : Nat) :
    hidden a b m r ^ B = (Rotor.Trials.learn a b m r)^B := rfl

/-- The numerator of the total variation distance in B independent batches
    is the number of all transcripts minus the number that remain hidden
    in every batch. -/
def tvNumerator (a b m r B : Nat) :=
  total a b m ^ B - hidden a b m r ^ B

theorem tvNumerator_formula (a b m r B : Nat) :
    tvNumerator a b m r B =
      (a+b)^(m*B) - (Rotor.Trials.learn a b m r)^B := by
  unfold tvNumerator total hidden
  rw [← Nat.pow_mul]

theorem tvNumerator_nonneg (a b m r B : Nat) :
    0 ≤ tvNumerator a b m r B := Nat.zero_le _

theorem tvNumerator_plus_hidden (a b m r B : Nat) :
    tvNumerator a b m r B + hidden a b m r ^ B = total a b m ^ B := by
  unfold tvNumerator
  have h := Nat.add_sub_of_le (Nat.pow_le_pow_left (hidden_le_total a b m r) B)
  omega

theorem zero_query (a b m B : Nat) :
    hidden a b m 0 ^ B = b^(m*B) := by
  unfold hidden
  rw [Rotor.Trials.no_reveal]
  exact (Nat.pow_mul _ _ _).symm

theorem full_query (a b m B : Nat) (h : m ≤ B) :
    hidden a b m B ^ B = total a b m ^ B := by
  unfold hidden total
  rw [Rotor.Trials.beyond a b m B h]

end Rotor.ParityTV
