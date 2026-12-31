module

public import TreeLaw.Capacity.Alphabet

/-!
Tie-breaking by a uniform draw from all largest-size maximizers.
The value and the distribution of that draw are invariant under
renaming vertices, provided the flags are renamed as well.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace TreeLaw.Capacity

variable {V : Type} [Fintype V] {d r : ℕ}
def score (z : Flags V d) (t : Finset V) :=
  (univ.filter (fun e : Edge V d => e ∈ z ∧ e.val ⊆ t)).card

def allowed (r : ℕ) (s : Finset V) := s.powerset.filter (fun t => t.card ≤ r)
def best (r : ℕ) (s : Finset V) (z : Flags V d) := (allowed r s).sup (score z)

def winners (r : ℕ) (s : Finset V) (z : Flags V d) :=
  (s.powersetCard (min r s.card)).filter fun t => score z t = best r s z

variable {s t u : Finset V} {z : Flags V d}

omit [Fintype V] in
theorem mem_allowed : t ∈ allowed r s ↔ t ⊆ s ∧ t.card ≤ r := by
  simp [allowed]

theorem score_mono (z : Flags V d) (tu : t ⊆ u) : score z t ≤ score z u := by
  apply card_le_card
  intro e he
  obtain ⟨m,a,k⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨m,a,k.trans tu⟩

theorem best_ge (z : Flags V d) (sub : t ⊆ s) (small : t.card ≤ r) :
    score z t ≤ best r s z :=
  le_sup (f := score z) (mem_allowed.mpr ⟨sub,small⟩)

theorem mem_winners :
    t ∈ winners r s z ↔ (t ⊆ s ∧ t.card = min r s.card) ∧ score z t = best r s z := by
  simp only [winners,mem_filter,mem_powersetCard]

theorem winner_exists (r : ℕ) (s : Finset V) (z : Flags V d) :
    (winners r s z).Nonempty := by
  have ne : (allowed r s).Nonempty := ⟨∅,mem_allowed.mpr (by simp)⟩
  obtain ⟨t,mt,top⟩ := exists_max_image (allowed r s) (score z) ne
  obtain ⟨ts,tr⟩ := mem_allowed.mp mt
  obtain ⟨u,tu,us,size⟩ := exists_subsuperset_card_eq ts
    (le_min tr (card_le_card ts)) (min_le_right _ _)
  refine ⟨u,mem_winners.mpr ⟨⟨us,size⟩,le_antisymm
    (best_ge z us (size.trans_le (min_le_left _ _))) ?_⟩⟩
  exact (Finset.sup_le top).trans (score_mono z tu)

theorem chosen {t : Finset V} (h : t ∈ winners r s z) :
    t ⊆ s ∧ t.card ≤ r ∧ score z t = best r s z := by
  obtain ⟨⟨sub,size⟩,eq⟩ := mem_winners.mp h
  exact ⟨sub,size.trans_le (min_le_left _ _),eq⟩

def draw (r : ℕ) (s : Finset V) (z : Flags V d) :=
  Dist.uniform (winners r s z) (winner_exists r s z)

def rate (r : ℕ) (s : Finset V) (z : Flags V d) (e : Edge V d) :=
  (draw r s z).pr fun t => e ∈ z ∧ e.val ⊆ t

theorem rate_sum (r : ℕ) (s : Finset V) (z : Flags V d) :
    ∑ e, rate r s z e = (best r s z : ℝ) := by
  unfold rate Dist.pr
  rw [← Dist.sum]
  refine Eq.trans ?_ ((draw r s z).const _)
  apply Dist.E_on
  intro t ht
  rw [hit_sum]
  rw [← (chosen (Dist.uniform_on (winner_exists r s z) ht)).2.2]
  unfold score
  congr 2
  ext
  simp

variable (π : Equiv.Perm V)

theorem score_rename (z : Flags V d) (t : Finset V) :
    score ((rename d π).setCongr z) (π.finsetCongr t) = score z t := by
  symm
  apply card_equiv (rename d π)
  intro e
  simp only [mem_filter,mem_univ,rename_sub,Equiv.setCongr_apply,
    Set.mem_image_equiv,Equiv.symm_apply_apply]

theorem best_rename (r : ℕ) (s : Finset V) (z : Flags V d) :
    best r (π.finsetCongr s) ((rename d π).setCongr z) = best r s z := by
  apply le_antisymm
  · apply Finset.sup_le
    intro t ht
    obtain ⟨u,rfl⟩ := π.finsetCongr.surjective t
    rw [score_rename]
    simp only [mem_allowed,Equiv.finsetCongr_apply,map_subset_map,card_map] at ht
    exact best_ge z ht.1 ht.2
  · apply Finset.sup_le
    intro t ht
    rw [← score_rename π z t]
    exact best_ge _ (map_subset_map.mpr (mem_allowed.mp ht).1) (by simpa using (mem_allowed.mp ht).2)

theorem winners_rename (r : ℕ) (s : Finset V) (z : Flags V d) (t : Finset V) :
    π.finsetCongr t ∈ winners r (π.finsetCongr s) ((rename d π).setCongr z) ↔
      t ∈ winners r s z := by
  simp only [mem_winners,best_rename,score_rename]
  simp only [Equiv.finsetCongr_apply,map_subset_map,card_map]

theorem rate_rename (r : ℕ) (s : Finset V) (z : Flags V d) (e : Edge V d) :
    rate r (π.finsetCongr s) ((rename d π).setCongr z) (rename d π e) = rate r s z e := by
  symm
  unfold rate Dist.pr draw
  apply Dist.uniform_relabel _ _ π.finsetCongr (winners_rename π r s z)
  intro t
  simp only [rename_sub,Equiv.setCongr_apply,Set.mem_image_equiv,Equiv.symm_apply_apply]

end TreeLaw.Capacity
