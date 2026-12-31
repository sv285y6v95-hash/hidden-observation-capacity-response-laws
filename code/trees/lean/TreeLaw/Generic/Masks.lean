module

public import TreeLaw.Generic.Law
public import Mathlib.Data.Fintype.Prod

/-!
One Boolean choice at each nonroot vertex. A mask is sampled by
independent (possibly nonidentical) retentions. Descendants of an
absent vertex still have their own independent bits.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace TreeLaw.Generic.Forest

def Masks : Forest → Type
  | nil => Unit
  | cons _ _ C R => Bool × Masks C × Masks R

@[instance_reducible] def enum : (F : Forest) → Fintype F.Masks
  | nil => inferInstanceAs (Fintype Unit)
  | cons _ _ C R =>
    letI := enum C
    letI := enum R
    inferInstanceAs (Fintype (Bool × C.Masks × R.Masks))

attribute [instance] enum

def bits (a p : ℝ) {C R : Forest} (d : Bool) (c : C.Masks) (r : R.Masks) :
    (cons a p C R).Masks := (d,c,r)

def chance : (F : Forest) → F.Masks → ℝ
  | nil, _ => 1
  | cons _ p C R, (d,c,r) =>
      (if d then p else 1 - p) * (chance C c * chance R r)

def msg (m : Model) : (F : Forest) → F.Masks → ℝ
  | nil, _ => m.base
  | cons a _ C R, (d,c,r) =>
      if d then m.op (m.emit a (msg m C c)) (msg m R r) else msg m R r

variable {F C R : Forest} {a p : ℝ} {m : Model}

theorem sum_masks (f : (cons a p C R).Masks → ℝ) :
    ∑ v, f v = (∑ c : C.Masks, ∑ r : R.Masks, f (bits a p true c r)) +
      (∑ c : C.Masks, ∑ r : R.Masks, f (bits a p false c r)) := by
  let g : Bool × C.Masks × R.Masks → ℝ := f
  change (∑ v, g v) = _
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [Fintype.sum_prod_type]
  rfl

@[simp] theorem chance_bits (d) (c : C.Masks) (r : R.Masks) :
    (cons a p C R).chance (bits a p d c r) =
      (if d then p else 1-p) * (C.chance c * R.chance r) := rfl

@[simp] theorem msg_bits (d) (c : C.Masks) (r : R.Masks) :
    (cons a p C R).msg m (bits a p d c r) =
      if d then m.op (m.emit a (C.msg m c)) (R.msg m r) else R.msg m r := rfl

theorem chance_total (F : Forest) : ∑ v, F.chance v = 1 := by
  induction F with
  | nil =>
    change (∑ _ : Unit, (1 : ℝ)) = 1
    simp
  | cons a p C R ih jh =>
    rw [sum_masks]
    simp only [chance_bits,ite_true,Bool.false_eq_true,ite_false,← mul_sum,← sum_mul,ih,jh]
    ring

theorem chance_pos (hf : F.sound) (v : F.Masks) : 0 < F.chance v := by
  induction F with
  | nil => exact one_pos
  | cons a p C R ih jh =>
    obtain ⟨d,c,r⟩ := v
    exact mul_pos (show 0 < if d then p else 1-p from
      by split; exact hf.2.1; exact sub_pos.mpr hf.2.2.1)
        (mul_pos (ih hf.2.2.2.1 c) (jh hf.2.2.2.2 r))

theorem msg_mem (F : Forest) (m) (v : F.Masks) : F.msg m v ∈ F.vals m := by
  induction F with
  | nil => exact neutral nil _
  | cons a p C R ih jh =>
    obtain ⟨d,c,r⟩ := v
    cases d
    · exact off a p C (jh r)
    · exact on a p (ih c) (jh r)

theorem sample_avg (F : Forest) (m : Model) (f : ℝ → ℝ) :
    ∑ v, F.chance v * f (F.msg m v) = F.avg m f := by
  induction F generalizing f with
  | nil =>
    change (∑ _ : Unit, 1 * f m.base) = f m.base
    simp
  | cons a p C R ih jh =>
    rw [sum_masks,avg,add_comm]
    simp only [chance_bits,msg_bits,ite_true,Bool.false_eq_true,ite_false,mul_assoc,← mul_sum]
    rw [← sum_mul,chance_total,one_mul]
    simp_rw [jh]
    rw [← ih (fun x => R.avg m (fun y => f (m.op (m.emit a x) y)))]
    congr 2
    refine sum_congr rfl fun c _ => ?_
    rw [jh (fun y => f (m.op (m.emit a (C.msg m c)) y))]

end TreeLaw.Generic.Forest
