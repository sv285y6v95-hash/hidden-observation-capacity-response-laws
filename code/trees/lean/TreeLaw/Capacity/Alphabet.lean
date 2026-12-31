module

public import TreeLaw.Finite.Uniform
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.Sigma

/-! A direct witness letter consists of a vertex set together with one
    bit per d-subset of that set. The decoder reads no mask information
    other than what is carried by the letter. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace TreeLaw.Capacity

abbrev Edge (V : Type) (d : ℕ) := {s : Finset V // s.card = d}
abbrev Flags (V : Type) (d : ℕ) := Set (Edge V d)
abbrev Letter (V : Type) (d r : ℕ) :=
  Σ i : Fin (r+1), Σ t : Edge V i.val, {e : Edge V d // e.val ⊆ t.val} → Bool

def letters (n d r : ℕ) := ∑ i ∈ range (r+1), n.choose i * 2^(i.choose d)

variable {V : Type} [Fintype V] {d r : ℕ}

theorem edges (V : Type) [Fintype V] (d : ℕ) :
    Fintype.card (Edge V d) = (Fintype.card V).choose d := Fintype.card_finset_len d

theorem subedges (t : Finset V) (d : ℕ) :
    (univ.filter (fun e : Edge V d => e.val ⊆ t)).card = t.card.choose d := by
  rw [← card_powersetCard]
  refine card_bij (fun e _ => e.val) ?_ ?_ ?_
  · exact fun e he => mem_powersetCard.mpr ⟨(mem_filter.mp he).2,e.property⟩
  · exact fun _ _ _ _ => Subtype.ext
  · intro s hs
    obtain ⟨st,sz⟩ := mem_powersetCard.mp hs
    exact ⟨⟨s,sz⟩,mem_filter.mpr ⟨mem_univ _,st⟩,rfl⟩

theorem alphabet (V : Type) [Fintype V] (d r : ℕ) :
    Fintype.card (Letter V d r) = letters (Fintype.card V) d r := by
  rw [letters,← Fin.sum_univ_eq_sum_range,Fintype.card_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.card_sigma]
  have each (t : Edge V i.val) :
      Fintype.card ({e : Edge V d // e.val ⊆ t.val} → Bool) = 2^(i.val.choose d) := by
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_subtype,subedges,t.property]
  simp only [each,sum_const,card_univ,smul_eq_mul,edges]

def send (t : Finset V) (small : t.card ≤ r) (z : Flags V d) : Letter V d r :=
  ⟨⟨t.card,Nat.lt_succ_of_le small⟩,⟨t,rfl⟩,fun e => decide (e.val ∈ z)⟩

def read (l : Letter V d r) : Flags V d :=
  {e | ∃ h : e.val ⊆ l.2.1.val, l.2.2 ⟨e,h⟩ = true}

omit [Fintype V] in
theorem read_send (t : Finset V) (small : t.card ≤ r) (z : Flags V d) (e : Edge V d) :
    e ∈ read (send t small z) ↔ e ∈ z ∧ e.val ⊆ t := by simp [read,send,and_comm]

theorem fits {Q : ℕ} (space : letters (Fintype.card V) d r ≤ Q) :
    Nonempty (Letter V d r ↪ Fin Q) := by
  rw [Function.Embedding.nonempty_iff_card_le,alphabet,Fintype.card_fin]
  exact space

def rename (d : ℕ) (π : Equiv.Perm V) : Equiv.Perm (Edge V d) :=
  π.finsetCongr.subtypeEquiv fun s => by simp

omit [Fintype V] in
theorem rename_sub (π : Equiv.Perm V) (e : Edge V d) (s : Finset V) :
    (rename d π e).val ⊆ π.finsetCongr s ↔ e.val ⊆ s := map_subset_map

theorem transitive (e f : Edge V d) : ∃ π : Equiv.Perm V, rename d π e = f := by
  let k : e.val ≃ f.val := Fintype.equivOfCardEq (by simp [e.property,f.property])
  refine ⟨k.extendSubtype,Subtype.ext ?_⟩
  change e.val.map k.extendSubtype.toEmbedding = f.val
  refine eq_of_subset_of_card_le ?_ (by simp [e.property,f.property])
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
  exact k.extendSubtype_mem j hj

end TreeLaw.Capacity
