module

public import TreeLaw.Square
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
/-! Recovering a column of the feasible-set incidence matrix from a cover. -/
@[expose] public section
namespace TreeLaw.Nested.Channel
variable {α β : Type} (c : Channel α β)

def Column (x y z : β) : Prop :=
  ∀ t, c.Reach x t → c.Reach z t → c.Reach y t

lemma reflection (h : c.Faithful) {A S : Set α} {u : β}
    (high : c.Reach (c.out A) u) (target : c.out S = u) :
    c.core A ⊆ c.core S := by
  subst u
  exact (c.through h _ _).mp high

theorem column (h : c.Faithful) {v : α} {A B : Set α} (miss : v ∉ c.core A)
    (add : c.core B = insert v (c.core A)) (S : Set α) :
    c.Column (c.out A) (c.out B) (c.out S) ↔ v ∈ c.core S := by
  constructor
  · intro t
    let D := c.core A ∪ c.core S
    have le : c.Reach (c.out B) (c.out D) := t _
      ⟨_,_,Set.subset_union_left,c.out_core A,rfl⟩
      ⟨_,_,Set.subset_union_right,c.out_core S,rfl⟩
    have sub := ((c.through h B D).mp le).trans (c.inside D)
    have mem : v ∈ c.core B := add.symm ▸ Set.mem_insert v _
    exact (show v ∈ c.core A ∨ v ∈ c.core S from sub mem).resolve_left miss
  · intro hv t a b
    obtain ⟨U,V,uv,eq,rfl⟩ := b
    apply (c.through h B V).mpr
    rw [add]
    have sv : c.core S ⊆ c.core V := (c.through h S V).mp ⟨U,V,uv,eq,rfl⟩
    exact Set.insert_subset (sv hv) ((c.through h A V).mp a)

def Exposed (v : α) := ∃ A B : Set α, v ∉ c.core A ∧ c.core B = insert v (c.core A)

/-- Ground elements can be identified with their distinct observable columns. -/
theorem unique_name (all : ∀ v, c.Exposed v) {u v : α}
    (eq : ∀ S, u ∈ c.core S ↔ v ∈ c.core S) : u = v := by
  obtain ⟨A,B,h,m⟩ := all u
  have hu : u ∈ c.core B := m.symm ▸ Set.mem_insert _ _
  have hv := (eq B).mp hu
  rw [m] at hv
  exact ((Set.mem_insert_iff.mp hv).resolve_right (fun t => h ((eq A).mpr t))).symm

end TreeLaw.Nested.Channel

namespace TreeLaw.Nested
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def follow (a x : K) := (1+a*x)⁻¹

lemma one_step {a : K} (ha : 0 < a) : Function.Injective (follow a) := by
  intro x y eq
  exact mul_left_cancel₀ ha.ne' (add_left_cancel (inv_injective eq))

def trunk (as : List K) (x : K) := as.foldr follow x

theorem injective_trunk {as : List K} (h : ∀ a ∈ as, 0 < a) :
    Function.Injective (trunk as) := by
  induction as with
  | nil => exact fun _ _ e => e
  | cons a l ih =>
    exact (one_step (h a (by simp))).comp (ih (fun b hb => h b (by simp [hb])))

theorem matching_extension {as : List K} (h : ∀ a ∈ as, 0 < a)
    {b x : K} (hb : 0 < b) (hx : 0 < x) :
    trunk as (follow b x) ≠ trunk as 1 := by
  intro e
  have f := injective_trunk h e
  have g : follow b 0 = 1 := by simp [follow]
  exact hx.ne' (one_step hb (f.trans g.symm))

theorem independent_extension {as : List K} (h : ∀ a ∈ as, 0 < a)
    {a b x : K} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    trunk as (follow a (follow b x)) ≠ trunk as (follow a 1) := by
  intro e
  have v := one_step ha (injective_trunk h e)
  exact matching_extension (as:=[]) (by simp) hb hx v

theorem read_edge {a b e : K} (ha : 0 < a) (hb : 0 < b) (he : 0 ≤ e) :
    (a+b) / ((a+b)/(1+e)) - 1 = e := by
  have h : a+b ≠ 0 := (add_pos ha hb).ne'
  have q : 1+e ≠ 0 := by positivity
  field_simp
  ring

theorem edge_or_fork {a b : K} (ha : 0 < a) (hb : 0 < b) :
    1+a+b < (1+a)*(1+b) := by nlinarith [mul_pos ha hb]

end TreeLaw.Nested
