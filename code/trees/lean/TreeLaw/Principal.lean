module

public import TreeLaw.Incidence
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
Principal events and covers. Accessibility is needed to find a single new
element in an interval. Independence of the coordinates enters only in
the last step, when an observed ratio is interpreted as a marginal.
-/
@[expose] public section
noncomputable section
open Classical
namespace TreeLaw.Nested.Channel

variable {α β : Type} (c : Channel α β)

theorem principal (h : c.Faithful) (A S : Set α) :
    c.Upper (c.out A) S ↔ c.core A ⊆ S := by
  rw [Upper, c.through h]
  exact ⟨fun e => e.trans (c.inside S), fun e => (c.fixed A) ▸ c.mono e⟩

def Accessible : Prop :=
  ∀ B : Set α, c.core B = B → B.Nonempty → ∃ v ∈ B, c.core (B \ {v}) = B \ {v}

def Cover (x y : β) : Prop :=
  c.Reach x y ∧ x ≠ y ∧ ∀ z, c.Reach x z → c.Reach z y → z = x ∨ z = y

variable [Fintype α]

/-- A minimal feasible set containing v loses exactly v at the first deletion. -/
theorem exposed_of_accessible (acc : c.Accessible)
    (ground : c.core Set.univ = Set.univ) (v : α) : c.Exposed v := by
  let pool := Finset.univ.filter (fun S : Set α => c.core S = S ∧ v ∈ S)
  have existsB : pool.Nonempty := ⟨Set.univ, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ground, Set.mem_univ _⟩⟩
  obtain ⟨B, hb, small⟩ := Finset.exists_min_image pool Set.ncard existsB
  obtain ⟨fixB, vb⟩ := (Finset.mem_filter.mp hb).2
  obtain ⟨u, ub, fixD⟩ := acc B fixB ⟨v,vb⟩
  have drop : B \ {u} ⊂ B := ⟨Set.sdiff_subset, fun e => (e ub).2 rfl⟩
  have uv : u = v := by
    by_contra ne
    have mem : B \ {u} ∈ pool := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,fixD,vb,Ne.symm ne⟩
    exact (not_lt.mpr (small _ mem)) (Set.ncard_lt_ncard drop)
  subst u
  refine ⟨B \ {v},B,?_,?_⟩
  · rw [fixD]
    exact fun h => h.2 rfl
  · rw [fixB,fixD,Set.insert_sdiff_self_of_mem vb]

/-- A shortest feasible witness outside A supplies a one-element extension inside B. -/
theorem extend (acc : c.Accessible) {A B : Set α}
    (fa : c.core A = A) (fb : c.core B = B) (ab : A ⊂ B) :
    ∃ v ∈ B, v ∉ A ∧ c.core (insert v A) = insert v A := by
  let pool := Finset.univ.filter (fun S : Set α => c.core S = S ∧ S ⊆ B ∧ ¬ S ⊆ A)
  have mem : B ∈ pool := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fb, Set.Subset.refl _, ab.2⟩
  obtain ⟨D, hd, small⟩ := Finset.exists_min_image pool Set.ncard ⟨B,mem⟩
  obtain ⟨fd,db,outside⟩ := (Finset.mem_filter.mp hd).2
  obtain ⟨w,wd,wa⟩ := Set.not_subset.mp outside
  obtain ⟨v,vd,fe⟩ := acc D fd ⟨w,wd⟩
  have inside : D \ {v} ⊆ A := by
    by_contra hn
    have drop : D \ {v} ⊂ D := ⟨Set.sdiff_subset, fun e => (e vd).2 rfl⟩
    have he : D \ {v} ∈ pool :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,fe,drop.1.trans db,hn⟩
    exact (not_lt.mpr (small _ he)) (Set.ncard_lt_ncard drop)
  have ds : D ⊆ insert v A := by
    intro u hu
    by_cases e : u = v
    · exact Or.inl e
    · exact Or.inr (inside ⟨hu,e⟩)
  have miss : v ∉ A := fun h => wa ((Set.insert_subset h (Set.Subset.refl _)) (ds wd))
  have dv : v ∈ c.core (insert v A) := c.mono ds (fd.symm ▸ vd)
  have sub : A ⊆ c.core (insert v A) := by
    have x := c.mono (Set.subset_insert v A)
    rwa [fa] at x
  exact ⟨v,db vd,miss,Set.Subset.antisymm (c.inside _) (Set.insert_subset dv sub)⟩

theorem cover_iff (h : c.Faithful) (acc : c.Accessible) (A B : Set α) :
    c.Cover (c.out A) (c.out B) ↔
      ∃ v, v ∉ c.core A ∧ c.core B = insert v (c.core A) := by
  constructor
  · rintro ⟨reach,ne,adj⟩
    have ab := (c.through h A B).mp reach
    have different : c.core A ≠ c.core B := fun e => ne (congrArg c.tag e)
    obtain ⟨v,vb,va,fixD⟩ := c.extend acc (c.fixed A) (c.fixed B)
      (Set.ssubset_iff_subset_ne.mpr ⟨ab,different⟩)
    let D := insert v (c.core A)
    have ad : c.Reach (c.out A) (c.out D) :=
      (c.through h _ _).mpr (fixD.symm ▸ Set.subset_insert v _)
    have db : c.Reach (c.out D) (c.out B) :=
      (c.through h _ _).mpr (fixD.symm ▸ Set.insert_subset vb ab)
    rcases adj _ ad db with eq|eq
    · have bad : D = c.core A := fixD.symm.trans (h _ _ eq)
      exact (va (bad ▸ (show v ∈ D from Set.mem_insert _ _))).elim
    · exact ⟨v,va,(h _ _ eq).symm.trans fixD⟩
  · rintro ⟨v,va,b⟩
    refine ⟨(c.through h _ _).mpr (by rw [b]; exact Set.subset_insert _ _),?_,?_⟩
    · intro eq
      exact va ((h _ _ eq).symm ▸ (show v ∈ c.core B from b.symm ▸ Set.mem_insert _ _))
    · rintro _ ⟨U,V,uv,e,rfl⟩ vb
      have av := (c.through h A V).mp ⟨U,V,uv,e,rfl⟩
      have sub := (c.through h V B).mp vb
      rw [b] at sub
      by_cases hv : v ∈ c.core V
      · right
        apply congrArg c.tag
        rw [b]
        exact Set.Subset.antisymm sub (Set.insert_subset hv av)
      · left
        exact congrArg c.tag (Set.Subset.antisymm
          (fun x hx => (Set.mem_insert_iff.mp (sub hx)).resolve_left
            (fun ex => hv (ex ▸ hx))) av)

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (w : Set α → K)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem upper_mass (h : c.Faithful) (A : Set α) :
    first w (c.Upper (c.out A)) = first w (fun S => c.core A ⊆ S) := by
  exact congrArg (first w) (funext fun S => propext (c.principal h A S))

/-- Product inclusion probabilities are a separate assumption from iid sampling of masks. -/
theorem retention (h : c.Faithful) (p : α → K) (hp : ∀ v, 0 < p v)
    (product : ∀ D : Set α, first w (fun S => D ⊆ S) = ∏ v ∈ D.toFinset, p v)
    {v : α} {A B : Set α} (miss : v ∉ c.core A) (add : c.core B = insert v (c.core A)) :
    first w (c.Upper (c.out B)) / first w (c.Upper (c.out A)) = p v := by
  have pos : 0 < ∏ u ∈ (c.core A).toFinset, p u := Finset.prod_pos fun u _ => hp u
  have elems : (c.core B).toFinset = insert v (c.core A).toFinset := by
    ext x
    simp [add]
  rw [c.upper_mass w h, c.upper_mass w h, product, product, elems,
    Finset.prod_insert (by simpa using miss), mul_div_cancel_right₀ _ pos.ne']

/-- Under the square test, each ground element has an observable cover
    whose incidence column and probability ratio recover that element. -/
theorem recover (pos : ∀ S, 0 < w S) (paths : c.Paths) (test : c.Test w)
    (acc : c.Accessible) (ground : c.core Set.univ = Set.univ)
    (p : α → K) (hp : ∀ v, 0 < p v)
    (product : ∀ D : Set α, first w (fun S => D ⊆ S) = ∏ v ∈ D.toFinset, p v)
    (v : α) :
    ∃ x y, c.Cover x y ∧ (∀ S, c.Column x y (c.out S) ↔ v ∈ c.core S) ∧
      first w (c.Upper y) / first w (c.Upper x) = p v := by
  have h := (c.criterion w pos paths).mp test
  obtain ⟨A,B,miss,add⟩ := c.exposed_of_accessible acc ground v
  exact ⟨_,_,(c.cover_iff h acc A B).mpr ⟨v,miss,add⟩,
    c.column h miss add, c.retention w h p hp product miss add⟩

end TreeLaw.Nested.Channel
