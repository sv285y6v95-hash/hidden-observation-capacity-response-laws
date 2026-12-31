module

public import TreeLaw.Generic.Grouping

/-!
After recovering an entire branch support, sum the masses on the
compatible part to get its absence probability. For a single active
signal, its mass factors into the activation probability, the
conditional child mass, and the neutral mass of all the other children.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace TreeLaw.Generic.Forest
variable {m : Model} {a b p q x y : ℝ} {C D R T : Forest}

theorem mass_total (F : Forest) (m : Model) : ∑ z ∈ F.vals m, F.mass m z = 1 := by
  simpa [avg_const] using (total F m (fun _ => 1)).symm

theorem mass_ext {F G : Forest} (same : F.vals m = G.vals m)
    (eq : ∀ x ∈ F.vals m, F.mass m x = G.mass m x) : ∀ f, F.avg m f = G.avg m f := by
  intro f
  rw [total,total,← same]
  exact sum_congr rfl fun x hx => by rw [eq x hx]

theorem scale_child (h : C.sound) (k : D.sound) (ha : 0 < a) (hb : 0 < b)
    (eq : (C.vals m).image (m.emit a) = (D.vals m).image (m.emit b)) :
    a = b ∧ C.vals m = D.vals m := by
  have le {U V : Forest} {i j : ℝ} (hv : V.sound) (hj : 0 < j)
      (e : (U.vals m).image (m.emit i) = (V.vals m).image (m.emit j)) : i ≤ j := by
    have mem := mem_image_of_mem (m.emit i) (neutral U m)
    rw [e] at mem
    obtain ⟨v,vv,ev⟩ := mem_image.mp mem
    have := m.strength_le hj (valid hv vv)
    rwa [ev,m.strength_peak] at this
  have ab := le_antisymm (le k hb eq) (le h ha eq.symm)
  subst b
  exact ⟨rfl,image_injective (m.emit_injective ha) eq⟩

variable (h : (cons a p C R).sound) (g : (cons a p C R).Regular)
include h g

theorem tail_mass (hy : y ∈ R.vals m) :
    (cons a p C R).mass m y = (1-p) * R.mass m y := by
  rw [mass,avg]
  have vanish : C.avg m (fun x => R.avg m (fun v =>
      if m.op (m.emit a x) v = y then 1 else 0)) = 0 := by
    refine Eq.trans ?_ (avg_const C m 0)
    apply avg_congr
    intro x hx
    refine Eq.trans ?_ (avg_const R m 0)
    apply avg_congr
    intro v hv
    exact ite_eq_right (fun (e : m.op (m.emit a x) v = y) => on_not_off h g hx hv (e.symm ▸ hy))
  rw [vanish,mul_zero,add_zero]
  rfl

theorem signal_mass (hx : x ∈ C.vals m) :
    (cons a p C R).mass m (m.emit a x) = p * (C.mass m x * R.mass m m.base) := by
  have no : m.emit a x ∉ R.vals m := by
    simpa only [Model.op_base] using on_not_off h g hx (neutral R m)
  have vanish : R.mass m (m.emit a x) = 0 := by
    refine Eq.trans ?_ (avg_const R m 0)
    apply avg_congr
    exact fun y hy => ite_eq_right fun (e : y = m.emit a x) => no (e ▸ hy)
  have inner {u} (hu : u ∈ C.vals m) :
      R.avg m (fun v => if m.op (m.emit a u) v = m.emit a x then 1 else 0) =
        R.mass m m.base * (if u = x then 1 else 0) := by
    by_cases e : u = x
    · subst u
      rw [ite_eq_left rfl,mul_one]
      apply avg_congr
      intro v hv
      have iff : m.op (m.emit a x) v = m.emit a x ↔ v = m.base :=
        ⟨fun t => (split_unique h g hx hv hx (neutral R m) (t.trans (m.op_base _).symm)).2,
          fun t => by rw [t,m.op_base]⟩
      simp only [iff]
    · rw [ite_eq_right e,mul_zero]
      refine Eq.trans ?_ (avg_const R m 0)
      apply avg_congr
      exact fun v hv => ite_eq_right fun t =>
        e (split_unique h g hu hv hx (neutral R m) (t.trans (m.op_base _).symm)).1
  unfold mass at vanish ⊢
  rw [avg,vanish,mul_zero,zero_add,avg_congr (fun _ hu => inner hu),avg_mul,mul_comm (R.mass m _)]
  rfl

theorem absence (m : Model) :
    ∑ y ∈ R.vals m, (cons a p C R).mass m y = 1 - p := by
  rw [sum_congr rfl (fun _ hy => tail_mass h g hy),← mul_sum,mass_total,mul_one]

variable (k : (cons a q D T).sound) (j : (cons a q D T).Regular)
include k j

theorem recover_prices (kids : C.vals m = D.vals m) (rest : R.vals m = T.vals m)
    (eq : ∀ f, (cons a p C R).avg m f = (cons a q D T).avg m f) :
    p = q ∧ (∀ f, C.avg m f = D.avg m f) ∧ (∀ f, R.avg m f = T.avg m f) := by
  have same (z) : (cons a p C R).mass m z = (cons a q D T).mass m z := eq _
  have price : p = q := by
    have l := absence h g m
    simp_rw [same,rest] at l
    rw [absence k j] at l
    exact (sub_right_injective l).symm
  subst q
  have rm (y) (hy : y ∈ R.vals m) : R.mass m y = T.mass m y := by
    have s := same y
    rw [tail_mass h g hy,tail_mass k j (rest ▸ hy)] at s
    exact mul_left_cancel₀ (sub_pos.mpr h.2.2.1).ne' s
  refine ⟨rfl,mass_ext kids ?_,mass_ext rest rm⟩
  intro x hx
  have s := same (m.emit a x)
  rw [signal_mass h g hx,signal_mass k j (kids ▸ hx),← rm _ (neutral R m)] at s
  exact mul_right_cancel₀ (mass_pos h.2.2.2.2 (neutral R m)).ne' (mul_left_cancel₀ h.2.1.ne' s)

end TreeLaw.Generic.Forest
