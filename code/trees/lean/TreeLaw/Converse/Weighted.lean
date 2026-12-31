module

public import TreeLaw.Converse.Channel

/-! Weighted fair-subgraph functionals. Their elementary convexity
    is used only along one coordinate at a time. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace TreeLaw.Capacity
variable {V : Type} [Fintype V] {d r : ℕ} {s t : Finset V}

def inside (d : ℕ) (t : Finset V) := univ.filter (fun e : Edge V d => e.val ⊆ t)

theorem mem_inside {e : Edge V d} : e ∈ inside d t ↔ e.val ⊆ t := by simp [inside]

theorem inside_mono (d : ℕ) (h : t ⊆ s) : inside d t ⊆ inside d s :=
  fun _ e => mem_inside.mpr ((mem_inside.mp e).trans h)

theorem inside_sees (S : Set V) (e : Edge V d) :
    e ∈ inside d S.toFinset ↔ sees S e := mem_inside.trans (sees_iff S e).symm

omit [Fintype V] in
theorem allowed_ne (r : ℕ) (s : Finset V) : (allowed r s).Nonempty :=
  ⟨∅,mem_allowed.mpr (by simp)⟩

def peak (r : ℕ) (s : Finset V) (w : Edge V d → ℝ) :=
  (allowed r s).sup' (allowed_ne r s) fun t => ∑ e ∈ inside d t, w e

theorem peak_ge (w : Edge V d → ℝ) (ts : t ⊆ s) (tr : t.card ≤ r) :
    ∑ e ∈ inside d t, w e ≤ peak r s w :=
  Finset.le_sup' (fun t => ∑ e ∈ inside d t, w e) (mem_allowed.mpr ⟨ts,tr⟩)

theorem peak_le {w : Edge V d → ℝ} {a : ℝ}
    (h : ∀ t : Finset V, t ⊆ s → t.card ≤ r → ∑ e ∈ inside d t, w e ≤ a) :
    peak r s w ≤ a := by
  apply Finset.sup'_le
  exact fun t ht => h t (mem_allowed.mp ht).1 (mem_allowed.mp ht).2

theorem peak_bounds (r : ℕ) (s : Finset V) {w : Edge V d → ℝ}
    (hw : ∀ e, 0 ≤ w e ∧ w e ≤ 1) : 0 ≤ peak r s w ∧ peak r s w ≤ load r d := by
  constructor
  · exact (sum_nonneg fun e _ => (hw e).1).trans (peak_ge w (empty_subset s) (by simp))
  · apply peak_le
    intro t _ small
    have size : (inside d t).card ≤ r.choose d := (subedges t d).trans_le
      (Nat.choose_le_choose d small)
    apply le_trans (sum_le_sum (g := fun _ => (1 : ℝ)) (fun e _ => (hw e).2))
    simp only [sum_const,nsmul_eq_mul,mul_one,load]
    exact_mod_cast size

theorem peak_fair (r : ℕ) (s : Finset V) (z : Flags V d) :
    peak r s (fun e => hit (e ∈ z)) = (best r s z : ℝ) := by
  have eq (t : Finset V) : ∑ e ∈ inside d t, hit (e ∈ z) = (score z t : ℝ) := by
    have same : (inside d t).filter (fun e => e ∈ z) =
        univ.filter (fun e : Edge V d => e ∈ z ∧ e.val ⊆ t) := by
      ext e
      simp [mem_inside,and_comm]
    calc
      _ = ∑ e ∈ inside d t, if e ∈ z then (1:ℝ) else 0 := by
        exact sum_congr rfl fun e _ => by by_cases h : e ∈ z <;> simp [h]
      _ = _ := by rw [← sum_filter,same]; simp [score]
  apply le_antisymm
  · apply peak_le
    intro t sub small
    rw [eq]
    exact_mod_cast best_ge z sub small
  · obtain ⟨t,m⟩ := winner_exists r s z
    obtain ⟨sub,small,h⟩ := chosen m
    rw [← h,← eq]
    exact peak_ge _ sub small

theorem peak_blend {w u v : Edge V d → ℝ} {b : ℝ} (hb : 0 ≤ b ∧ b ≤ 1)
    (h : ∀ e ∈ inside d s, w e = b*u e + (1-b)*v e) :
    peak r s w ≤ b*peak r s u + (1-b)*peak r s v := by
  apply peak_le
  intro t ts tr
  rw [sum_congr rfl (fun e m => h e (inside_mono d ts m)),sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (peak_ge u ts tr) hb.1)
    (mul_le_mul_of_nonneg_left (peak_ge v ts tr) (sub_nonneg.mpr hb.2))

theorem peak_distance {w u : Edge V d → ℝ} (r : ℕ) (s : Finset V) :
    |peak r s w - peak r s u| ≤ ∑ e ∈ inside d s, |w e - u e| := by
  have aux (w u : Edge V d → ℝ) :
      peak r s w ≤ peak r s u + ∑ e ∈ inside d s, |w e - u e| := by
    apply peak_le
    intro t ts tr
    apply le_trans _ (add_le_add (peak_ge u ts tr)
      (sum_le_sum_of_subset_of_nonneg (f := fun e => |w e-u e|) (inside_mono d ts)
        (fun _ _ _ => abs_nonneg _)))
    rw [← sum_add_distrib]
    exact sum_le_sum fun e _ => by linarith [le_abs_self (w e - u e)]
  have b := aux u w
  simp_rw [abs_sub_comm (u _) (w _)] at b
  exact abs_le.mpr ⟨by linarith,by linarith [aux w u]⟩

theorem peak_congr {w u : Edge V d → ℝ} (r : ℕ) (h : ∀ e ∈ inside d s, w e = u e) :
    peak r s w = peak r s u := by
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  exact (peak_distance r s).trans_eq (sum_eq_zero fun e m => by rw [h e m,sub_self,abs_zero])

end TreeLaw.Capacity
