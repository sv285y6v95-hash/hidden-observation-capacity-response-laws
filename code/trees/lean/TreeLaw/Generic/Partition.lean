module

public import TreeLaw.Generic.Masks

/-!
An explicit partition sum over subsets of edges (matching) or vertices
(independent sets). At a branch the bit t selects the incoming edge
or the child vertex, respectively. The flag free says that the parent
allows a selection. In matching, a selected edge consumes its two
endpoints. In independent sets, a selected vertex forbids selections
at its children but leaves its siblings unconstrained. A missing vertex
does not erase the components below it.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace TreeLaw.Generic.Forest

def child (m : Model) (live t : Bool) :=
  match m with
  | .matching => live && !t
  | .independent => !t

def siblings (m : Model) (free t : Bool) :=
  match m with
  | .matching => free && !t
  | .independent => free

def legal (m : Model) : (F : Forest) → F.Masks → Bool → F.Masks → Prop
  | nil, _, _, _ => True
  | cons _ _ C R, (l,c,r), free, (t,u,v) =>
    (t = true → l = true ∧ free = true) ∧
    legal m C c (child m l t) u ∧ legal m R r (siblings m free t) v

def wt : (F : Forest) → F.Masks → ℝ
  | nil, _ => 1
  | cons a _ C R, (t,u,v) => (if t then a else 1) * (wt C u * wt R v)

def term (F : Forest) (m : Model) (l : F.Masks) (free : Bool) (s : F.Masks) :=
  if F.legal m l free s then F.wt s else 0

def Z (F : Forest) (m : Model) (l : F.Masks) (free : Bool) :=
  ∑ s, F.term m l free s

/-- Numerator is the partition function with the root removed.
    In independent sets, factor the root activity out of the occupied term. -/
def ratio (F : Forest) (m : Model) (b : ℝ) (l : F.Masks) :=
  match m with
  | .matching => F.Z m l false / F.Z m l true
  | .independent => F.Z m l true / (F.Z m l true + b * F.Z m l false)

def localFactor (a : ℝ) (l free t : Bool) :=
  if t then if l && free then a else 0 else 1

variable {m : Model} {F C R : Forest} {a p b : ℝ}

theorem term_bits (m : Model) (l free t : Bool) (c u : C.Masks) (r v : R.Masks) :
    (cons a p C R).term m (bits a p l c r) free (bits a p t u v) =
      localFactor a l free t *
        (C.term m c (child m l t) u * R.term m r (siblings m free t) v) := by
  have e : (cons a p C R).legal m (bits a p l c r) free (bits a p t u v) ↔
      (t = true → l = true ∧ free = true) ∧
        C.legal m c (child m l t) u ∧ R.legal m r (siblings m free t) v := Iff.rfl
  have i : (cons a p C R).wt (bits a p t u v) = (if t then a else 1) * (C.wt u * R.wt v) := rfl
  simp only [term,e,i]
  by_cases c₁ : C.legal m c (child m l t) u <;>
    by_cases c₂ : R.legal m r (siblings m free t) v <;>
      simp [c₁,c₂,localFactor]
  cases t <;> simp

@[simp] theorem Z_nil (l : nil.Masks) (m : Model) (free : Bool) : nil.Z m l free = 1 := by
  let g : Unit → ℝ := nil.term m l free
  change (∑ s, g s) = _
  rw [Fintype.sum_unique]
  unfold g term
  rw [ite_eq_left (show nil.legal m l free () from trivial)]
  rfl

theorem Z_bits (m : Model) (l free : Bool) (c : C.Masks) (r : R.Masks) :
    (cons a p C R).Z m (bits a p l c r) free =
      localFactor a l free true *
        (C.Z m c (child m l true) * R.Z m r (siblings m free true)) +
      C.Z m c (child m l false) * R.Z m r (siblings m free false) := by
  unfold Z
  rw [sum_masks]
  simp only [term_bits,← mul_sum,← sum_mul]
  simp [localFactor]

end TreeLaw.Generic.Forest
