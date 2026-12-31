module

public import TreeLaw.Names

/-!
A direct formulation of the inverse problem. Two finite antimatroids may
live on different ground types. The only shared type is the response alphabet.
The data compared below consist solely of masses of individual label pairs.
-/
@[expose] public section
noncomputable section
open Classical Finset

namespace TreeLaw.Nested
variable {α β γ K : Type} [Field K] [LinearOrder K]

namespace Report

/-- Relabelling the elements by the observable columns encodes exactly the
    pairs (feasible set, response). No assertion is made about r off the family. -/
structure Encodes (J : Report β K) (F : Antimatroid α) (r : Set α → β)
    (f : α → Set β) : Prop where
  inj : Function.Injective f
  onto : Set.range f = names J
  graph : ∀ S z, (F.good S ∧ r S = z) ↔ (seen J z ∧ row J z = f '' S)

theorem Encodes.compare {J : Report β K}
    {F : Antimatroid α} {G : Antimatroid γ} {r : Set α → β} {s : Set γ → β}
    {f : α → Set β} {g : γ → Set β}
    (a : Encodes J F r f) (b : Encodes J G s g) :
    ∃ e : α ≃ γ, (∀ v, g (e v) = f v) ∧
      ∀ S z, (F.good S ∧ r S = z) ↔ (G.good (e '' S) ∧ s (e '' S) = z) := by
  have rep (v : α) : ∃ u, g u = f v := by
    change f v ∈ Set.range g
    rw [b.onto,← a.onto]
    exact ⟨v,rfl⟩
  choose k hk using rep
  have bij : Function.Bijective k := by
    constructor
    · intro u v eq
      exact a.inj (by rw [← hk,← hk,eq])
    · intro u
      have m : g u ∈ Set.range f := by rw [a.onto,← b.onto]; exact ⟨u,rfl⟩
      obtain ⟨v,hv⟩ := m
      exact ⟨v,b.inj ((hk v).trans hv)⟩
  let e := Equiv.ofBijective k bij
  have rel (v) : g (e v) = f v := hk v
  refine ⟨e,rel,fun S z => ?_⟩
  rw [a.graph,b.graph,Set.image_image]
  simp only [rel]

end Report

namespace Antimatroid
variable [Fintype α] [Fintype γ] [IsStrictOrderedRing K]
variable (F : Antimatroid α) (r : Set α → β) (w : Set α → K)

abbrev table := (F.channel r).report w

theorem support_order (pos : ∀ S, 0 < w S) (dist : F.Distinguishes r)
    {A B} (ga : F.good A) (gb : F.good B) :
    Report.below (F.table r w) (r A) (r B) ↔ A ⊆ B := by
  let c := F.channel r
  have ea : c.out A = r A := congrArg r (F.fixed ga)
  have eb : c.out B = r B := congrArg r (F.fixed gb)
  rw [← ea,← eb,c.below_iff w pos,c.through ((F.faithful_iff r).mpr dist)]
  change F.core A ⊆ F.core B ↔ _
  rw [F.fixed ga,F.fixed gb]

theorem support_cover (pos : ∀ S, 0 < w S) (dist : F.Distinguishes r)
    {A B} (ga : F.good A) (gb : F.good B) :
    Report.cover (F.table r w) (r A) (r B) ↔ ∃ v, v ∉ A ∧ B = insert v A := by
  let c := F.channel r
  have ea : c.out A = r A := congrArg r (F.fixed ga)
  have eb : c.out B = r B := congrArg r (F.fixed gb)
  rw [← ea,← eb,c.cover_observed w pos,
    c.cover_iff ((F.faithful_iff r).mpr dist) (F.accessible r)]
  change (∃ v, v ∉ F.core A ∧ F.core B = insert v (F.core A)) ↔ _
  rw [F.fixed ga,F.fixed gb]

theorem encoding (pos : ∀ S, 0 < w S) (spans : F.Spans)
    (dist : F.Distinguishes r) :
    Report.Encodes (F.table r w) F r (F.channel r).fingerprint := by
  let c := F.channel r
  have h : c.Faithful := (F.faithful_iff r).mpr dist
  have ground : c.core Set.univ = Set.univ := F.ground spans
  have acc := F.accessible r
  have inj := c.fingerprint_injective h acc ground
  refine ⟨inj,(c.names_eq w pos h acc ground).symm,fun S z => ?_⟩
  rw [c.seen_iff w pos]
  constructor
  · rintro ⟨g,rfl⟩
    have eq : c.out S = r S := congrArg r (F.fixed g)
    have fix : c.core S = S := F.fixed g
    exact ⟨⟨S,eq⟩,by rw [← eq,c.row_eq w pos h acc ground,fix]⟩
  · rintro ⟨⟨T,rfl⟩,row⟩
    rw [c.row_eq w pos h acc ground] at row
    have eq : c.core T = S := inj.image_injective row
    subst S
    exact ⟨F.good_core T,rfl⟩

/-- Structural recovery from iid positive masks, with no assumption of
    independent coordinates. -/
theorem reconstruct (pos : ∀ S, 0 < w S) (norm : ∑ S, w S = 1)
    (spans : F.Spans) (sep : F.Separates r) :
    Report.passes (F.table r w) ↔ ∃ f, Report.Encodes (F.table r w) F r f := by
  rw [F.square_law r w pos norm sep]
  constructor
  · exact fun h => ⟨_,F.encoding r w pos spans h⟩
  · rintro ⟨f,h⟩ A B ga gb eq
    exact h.inj.image_injective (((h.graph A (r B)).mp ⟨ga,eq⟩).2.symm.trans
      ((h.graph B (r B)).mp ⟨gb,rfl⟩).2)

theorem decoder (p : α → K) (hp : ∀ i, 0 < p i) (hu : ∀ i, p i < 1)
    (spans : F.Spans) (sep : F.Separates r) (pass : Report.passes (F.table r (toss p))) :
    ∃ f, Report.Encodes (F.table r (toss p)) F r f ∧
      ∀ L k, Report.priced (F.table r (toss p)) L k ↔ ∃ v, f v = L ∧ p v = k := by
  have pos := toss.positive p hp hu
  have ds := (F.square_law r _ pos (toss.total p) sep).mp pass
  exact ⟨_,F.encoding r _ pos spans ds,(F.channel r).priced_iff p hp hu
    ((F.faithful_iff r).mpr ds) (F.accessible r) (F.ground spans)⟩

/-- The weighted inverse, including all retention probabilities and the
    complete labelled feasible family. The competing ground set may have any size. -/
theorem identify (G : Antimatroid γ) (s : Set γ → β) (p : α → K) (q : γ → K)
    (hp : ∀ i, 0 < p i) (hu : ∀ i, p i < 1) (hq : ∀ i, 0 < q i) (hv : ∀ i, q i < 1)
    (sf : F.Spans) (sg : G.Spans) (sr : F.Separates r) (ss : G.Separates s)
    (pass : Report.passes (F.table r (toss p)))
    (atoms : ∀ x y, Report.atom (F.table r (toss p)) x y =
      Report.atom (G.table s (toss q)) x y) :
    ∃ e : α ≃ γ, (∀ v, q (e v) = p v) ∧
      ∀ S z, (F.good S ∧ r S = z) ↔ (G.good (e '' S) ∧ s (e '' S) = z) := by
  have law : F.table r (toss p) = G.table s (toss q) :=
    (F.channel r).report_eq_of_atoms _ (G.channel s) _ atoms
  obtain ⟨f,a,ap⟩ := F.decoder r p hp hu sf sr pass
  obtain ⟨g,b,bp⟩ := G.decoder s q hq hv sg ss (law ▸ pass)
  rw [← law] at b bp
  obtain ⟨e,rel,graph⟩ := a.compare b
  refine ⟨e,fun v => ?_,graph⟩
  obtain ⟨u,eq,m⟩ := (bp _ _).mp ((ap _ _).mpr ⟨v,rfl,rfl⟩)
  exact (congrArg q (b.inj ((rel v).trans eq.symm))).trans m

end Antimatroid
end TreeLaw.Nested
