module

public import TreeLaw.Generic.Forest

/-! Finite expectation identities, including explicit summation over
    the observed support and exchange of the order of two independent branches. -/
@[expose] public section
noncomputable section
namespace TreeLaw.Generic.Forest
open Classical Finset
variable {F G C D R : Forest} {m : Model} {a b p q x : ℝ}

def mass (F : Forest) (m : Model) (x : ℝ) :=
  F.avg m fun y => if y = x then 1 else 0

theorem total (F : Forest) (m : Model) (f : ℝ → ℝ) :
    F.avg m f = ∑ x ∈ F.vals m, f x * F.mass m x := by
  let g (x y : ℝ) := f x * if y = x then 1 else 0
  have eq (y) (hy : y ∈ F.vals m) : f y = ∑ x ∈ F.vals m, g x y := by
    simp [g,hy]
  rw [avg_congr eq,avg_sum]
  apply sum_congr rfl
  intro x _
  exact avg_mul F m (f x) _

theorem mass_pos (h : F.sound) (hx : x ∈ F.vals m) : 0 < F.mass m x :=
  avg_pos (f := fun y => if y = x then 1 else 0) h (by intro; split <;> norm_num) hx (by simp)

theorem mass_at_read (F : Forest) (m : Model) (hb : 0 < b) (x : ℝ) :
    F.atoms m b (Model.read b x) = F.mass m x := by
  simp only [atoms,Model.read_injective hb |>.eq_iff,mass]

theorem exchange (F G : Forest) (m : Model) (f : ℝ → ℝ → ℝ) :
    F.avg m (fun x => G.avg m (f x)) = G.avg m (fun y => F.avg m (fun x => f x y)) := by
  rw [total,total G]
  simp_rw [total G,total F,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem avg_add (F : Forest) (m : Model) (f g : ℝ → ℝ) :
    F.avg m (fun x => f x + g x) = F.avg m f + F.avg m g := by
  rw [total,total F m f,total F m g]
  simp [add_mul,sum_add_distrib]

theorem swap_avg (a p b q : ℝ) (C D R : Forest) (m : Model) (f : ℝ → ℝ) :
    (cons a p C (cons b q D R)).avg m f = (cons b q D (cons a p C R)).avg m f := by
  have cross : C.avg m (fun x => D.avg m (fun y =>
      R.avg m (fun z => f (m.op (m.emit a x) (m.op (m.emit b y) z))))) =
      D.avg m (fun y => C.avg m (fun x =>
        R.avg m (fun z => f (m.op (m.emit b y) (m.op (m.emit a x) z))))) := by
    rw [exchange C D]
    exact avg_congr fun y _ => avg_congr fun x _ => avg_congr fun z _ =>
      congrArg f (m.inter _ _ _)
  simp only [avg,avg_add,avg_mul]
  rw [cross]
  ring

theorem support_ext (hf : F.sound) (hg : G.sound)
    (eq : ∀ x, F.atoms m a x = G.atoms m b x) : F.support m a = G.support m b := by
  ext x
  rw [mem_support hf,mem_support hg,eq]

theorem vals_ext (hf : F.sound) (hg : G.sound)
    (eq : ∀ f, F.avg m f = G.avg m f) : F.vals m = G.vals m := by
  let r := Model.read 1
  have e : F.support m 1 = G.support m 1 := support_ext hf hg fun _ => eq _
  exact Finset.image_injective (Model.read_injective one_pos) e

theorem raw_ext (hb : 0 < b) (supp : F.vals m = G.vals m)
    (eq : ∀ x, F.atoms m b x = G.atoms m b x) : ∀ f, F.avg m f = G.avg m f := by
  intro f
  rw [total,total,supp]
  refine sum_congr rfl fun x _ => ?_
  rw [← mass_at_read F m hb,← mass_at_read G m hb,eq]

/-- The neutral independent-set response reads off the root activity.
    In the matching model the auxiliary root scale is fixed at one. -/
theorem read_scale (hf : F.sound) (hg : G.sound) (ha : 0 < a) (hb : 0 < b)
    (ma : m = .matching → a = 1) (mb : m = .matching → b = 1)
    (eq : F.support m a = G.support m b) :
    a = b ∧ F.vals m = G.vals m := by
  have scale : a = b := by
    cases m with
    | matching => exact (ma rfl).trans (mb rfl).symm
    | independent =>
      have le {U V : Forest} {i j : ℝ} (hv : V.sound) (hj : 0 < j)
          (same : U.support .independent i = V.support .independent j) : i ≤ j := by
        have mem : Model.read i 1 ∈ U.support .independent i := mem_image_of_mem _
          (neutral U .independent)
        rw [same,support] at mem
        obtain ⟨u,hu,eu⟩ := mem_image.mp mem
        have e : j*u = i*1 := add_left_cancel (inv_injective eu)
        rw [mul_one] at e
        exact e ▸ mul_le_of_le_one_right hj.le (valid hv hu).2
      exact le_antisymm (le hg hb eq) (le hf ha eq.symm)
  subst b
  exact ⟨rfl,Finset.image_injective (Model.read_injective ha) eq⟩

end TreeLaw.Generic.Forest
