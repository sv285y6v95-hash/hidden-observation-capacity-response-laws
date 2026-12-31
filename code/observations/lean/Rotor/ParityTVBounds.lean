import Rotor.ParityTV
/-!
Monotonicity consequences of the exact finite batch counts.
These statements use only natural-number multiplicities and make no
probabilistic normalization claim.
-/
namespace Rotor.ParityTV

 theorem hidden_mono_budget (a b m r s : Nat) (hrs : r ≤ s) :
    hidden a b m r ≤ hidden a b m s := by
  unfold hidden Rotor.Trials.learn
  apply Rotor.Trials.monotone
  intro k hk
  unfold Rotor.Trials.pass
  split <;> split <;> omega

 theorem revealed_anti_budget (a b m r s : Nat) (hrs : r ≤ s) :
    revealed a b m s ≤ revealed a b m r := by
  unfold revealed
  exact Nat.sub_le_sub_left (hidden_mono_budget a b m r s hrs) (total a b m)

 theorem batch_hidden_mono (a b m r s B : Nat) (hrs : r ≤ s) :
    hidden a b m r ^ B ≤ hidden a b m s ^ B := by
  exact Nat.pow_le_pow_left (hidden_mono_budget a b m r s hrs) B

 theorem tvNumerator_anti_budget (a b m r s B : Nat) (hrs : r ≤ s) :
    tvNumerator a b m s B ≤ tvNumerator a b m r B := by
  unfold tvNumerator
  exact Nat.sub_le_sub_left (batch_hidden_mono a b m r s B hrs) (total a b m ^ B)

 theorem tvNumerator_zero_query (a b m B : Nat) :
    tvNumerator a b m 0 B = (a+b)^(m*B) - b^(m*B) := by
  rw [tvNumerator_formula]
  rw [Rotor.Trials.no_reveal]
  exact congrArg (fun x => (a+b)^(m*B) - x) (Nat.pow_mul b m B).symm

 theorem tvNumerator_full_query (a b m B : Nat) (h : m ≤ B) :
    tvNumerator a b m B B = 0 := by
  rw [tvNumerator]
  have htotal : hidden a b m B ^ B = total a b m ^ B := full_query a b m B h
  omega

end Rotor.ParityTV
