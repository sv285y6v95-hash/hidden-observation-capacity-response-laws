module

public import TreeLaw.Capacity.Direct
public import TreeLaw.Finite.Sampling

/-! Explicit local encoding and decoding. Equality of the visible
    restrictions implies equality of the entire output distribution. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace TreeLaw.Capacity
variable {V : Type} [Fintype V] {d r : ℕ} {s t : Finset V} {z z' : Flags V d}

def Agree (s : Finset V) (z z' : Flags V d) :=
  ∀ e : Edge V d, e.val ⊆ s → (e ∈ z ↔ e ∈ z')

def packet (r : ℕ) (z : Flags V d) (t : Finset V) : Letter V d r :=
  if h : t.card ≤ r then send t h z else send ∅ (by simp) z

def encoder (r : ℕ) (s : Finset V) (z : Flags V d) := (draw r s z).map (packet r z)

omit [Fintype V] in
theorem packet_read (small : t.card ≤ r) (z : Flags V d) (e : Edge V d) :
    e ∈ read (packet r z t) ↔ e ∈ z ∧ e.val ⊆ t := by
  simp only [packet,dite_eq_left small,read_send]

namespace Agree

theorem score_eq (h : Agree s z z') (sub : t ⊆ s) : score z t = score z' t := by
  unfold score
  congr 1
  ext e
  by_cases he : e.val ⊆ t
  · simp [he,h e (he.trans sub)]
  · simp [he]

theorem best_le (h : Agree s z z') (r : ℕ) : best r s z ≤ best r s z' := by
  apply Finset.sup_le
  intro u hu
  obtain ⟨sub,sz⟩ := mem_allowed.mp hu
  rw [h.score_eq sub]
  exact best_ge _ sub sz

theorem same_winners (h : Agree s z z') (r : ℕ) : winners r s z = winners r s z' := by
  have h' : Agree s z' z := fun e sub => (h e sub).symm
  have eq := le_antisymm (h.best_le r) (h'.best_le r)
  ext t
  by_cases sub : t ⊆ s
  · rw [mem_winners,mem_winners,h.score_eq sub,eq]
  · simp [mem_winners,sub]

theorem same_draw (h : Agree s z z') (r : ℕ) : draw r s z = draw r s z' := by
  apply Dist.by_mass
  funext t
  simp only [draw,Dist.uniform,h.same_winners r]
  congr 1

omit [Fintype V] in
theorem same_packet (h : Agree s z z') (sub : t ⊆ s) (small : t.card ≤ r) :
    packet r z t = packet r z' t := by
  have eq : (fun e : {e : Edge V d // e.val ⊆ t} => decide (e.val ∈ z)) =
      (fun e => decide (e.val ∈ z')) := by
    funext e
    simp [h e.val (e.property.trans sub)]
  simp only [packet,dite_eq_left small,send,eq]

theorem local_encoder (h : Agree s z z') (r : ℕ) : encoder r s z = encoder r s z' := by
  rw [encoder,encoder,← h.same_draw r]
  apply Dist.map_on
  intro t ht
  obtain ⟨sub,small,_⟩ := chosen (Dist.uniform_on (winner_exists r s z) ht)
  exact h.same_packet sub small

end Agree

theorem encoder_support {l : Letter V d r} (h : (encoder r s z).pm l ≠ 0) :
    ∃ t ∈ winners r s z, l = packet r z t ∧
      ∀ e, e ∈ read l ↔ e ∈ z ∧ e.val ⊆ t := by
  obtain ⟨t,m,rfl⟩ := Dist.map_support _ h
  have good := Dist.uniform_on (winner_exists r s z) m
  exact ⟨t,good,rfl,packet_read (chosen good).2.1 z⟩

theorem encoded_rate (r : ℕ) (s : Finset V) (z : Flags V d) (e : Edge V d) :
    (encoder r s z).pr (fun l => e ∈ read l) = rate r s z e := by
  rw [Dist.pr,encoder,Dist.map_E]
  apply Dist.E_on
  intro t ht
  rw [packet_read (chosen (Dist.uniform_on (winner_exists r s z) ht)).2.1]

theorem rate_local (h : Agree s z z') (r : ℕ) (e : Edge V d) :
    rate r s z e = rate r s z' e := by
  rw [← encoded_rate,← encoded_rate,h.local_encoder]

namespace Setting
variable (A : Setting V d r)

/-- The mask is integrated out. A trial returns only the letter. -/
def trial (z : Flags V d) := A.masks.mix fun S => encoder r S.toFinset z

theorem trial_rate (z : Flags V d) (e : Edge V d) :
    (A.trial z).pr (fun l => e ∈ read l) = A.report z e := by
  rw [Dist.pr,trial,Dist.mix_E]
  exact Dist.E_congr _ fun S => encoded_rate r S.toFinset z e

theorem no_false {z : Flags V d} {l : Letter V d r} (h : (A.trial z).pm l ≠ 0) :
    read l ⊆ z := by
  obtain ⟨S,_,hs⟩ := Dist.mix_support _ h
  obtain ⟨_,_,_,see⟩ := encoder_support hs
  exact fun e he => ((see e).mp he).1

theorem direct {Q : ℕ} (space : letters (Fintype.card V) d r ≤ Q) :
    Nonempty (Letter V d r ↪ Fin Q) ∧
    (∑ e, (Dist.flat (Flags V d)).E (fun z => (A.trial z).pr fun l => e ∈ read l)) = A.maximum ∧
    ∀ e, (Dist.flat (Flags V d)).E (fun z => (A.trial z).pr fun l => e ∈ read l) = A.theta/2 ∧
      ((Dist.flat (Flags V d)).E (fun z =>
        hit (e ∈ z) * (A.trial z).pr fun l => e ∈ read l)) /
        (Dist.flat (Flags V d)).pr (fun z => e ∈ z) = A.theta := by
  simp only [A.trial_rate]
  exact ⟨fits space,A.yield_sum,fun e => ⟨A.unconditional e,A.conditional e⟩⟩

end Setting
end TreeLaw.Capacity
