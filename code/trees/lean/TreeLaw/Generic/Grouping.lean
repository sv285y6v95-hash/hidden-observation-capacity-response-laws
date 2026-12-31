module

public import TreeLaw.Generic.Projection

/-!
At a fixed observed atom t, test which other atoms can be combined
with t. When t is a one-child signal, the compatible values are exactly
the support of the other children. The incompatible indecomposables
are the complete set of signals of that one child.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace TreeLaw.Generic
namespace Model

def indiv (m : Model) (U : Finset ℝ) (t : ℝ) : Prop :=
  t ∈ U ∧ t ≠ m.base ∧
  ∀ u ∈ U, ∀ v ∈ U, m.op u v = t → u = m.base ∨ v = m.base

def others (m : Model) (U : Finset ℝ) (t : ℝ) := U.filter (fun v => m.op t v ∈ U)
def group (m : Model) (U : Finset ℝ) (t : ℝ) :=
  U.filter (fun v => m.indiv U v ∧ m.op t v ∉ U)

end Model

namespace Forest
variable {m : Model} {a p x y z u v : ℝ} {C R : Forest}
variable (h : (cons a p C R).sound) (g : (cons a p C R).Regular)
include h g

theorem on_not_off (hx : x ∈ C.vals m) (hy : y ∈ R.vals m) :
    m.op (m.emit a x) y ∉ R.vals m := by
  intro r
  exact m.active h.1 m.valid_base (Spec.unique g.2 (on_mark h g hx hy) (off_mark h g r))

theorem no_double (hx : x ∈ C.vals m) (hy : y ∈ R.vals m)
    (hu : u ∈ C.vals m) (hv : v ∈ R.vals m) :
    m.op (m.op (m.emit a x) y) (m.op (m.emit a u) v) ∉ (cons a p C R).vals m := by
  intro mem
  have both := Spec.op m (on_mark h g hx hy) (on_mark h g hu hv)
  have val := m.valid_emit h.1.le m.valid_base
  have ne := m.active h.1 m.valid_base
  rcases at_cons.mp mem with r | ⟨i,hi,j,hj,e⟩
  · exact ne (m.stop val val (Spec.unique g.2 both (off_mark h g r))).1
  · have eq := Spec.agree g.2 both (on_mark h g hi hj) e.symm
    exact ne (m.cancel val (eq.trans (m.op_base _).symm))

theorem no_pair (hx : x ∈ C.vals m) (hu : u ∈ C.vals m) (hv : v ∈ R.vals m) :
    m.op (m.emit a x) (m.op (m.emit a u) v) ∉ (cons a p C R).vals m := by
  simpa only [Model.op_base] using no_double h g hx (neutral R m) hu hv

theorem pure (hx : x ∈ C.vals m) :
    m.indiv ((cons a p C R).vals m) (m.emit a x) := by
  refine ⟨alone a p R hx,m.active h.1 (valid h.2.2.2.1 hx),?_⟩
  intro u hu v hv e
  rcases at_cons.mp hu with r | ⟨i,hi,j,hj,rfl⟩
  · rcases at_cons.mp hv with s | ⟨k,hk,l,hl,rfl⟩
    · have eq := Spec.agree g.2 (Spec.op m (off_mark h g r) (off_mark h g s))
        (signal_mark h g hx) e
      rw [m.base_op] at eq
      exact (m.active h.1 m.valid_base eq.symm).elim
    · have eq := Spec.agree g.2 (Spec.op m (off_keep h r) (on_keep h g hk hl))
        (signal_keep h g hx) e
      exact Or.inl (m.stop (valid h.2.2.2.2 r) (valid h.2.2.2.2 hl) eq).1
  · rcases at_cons.mp hv with s | ⟨k,hk,l,hl,rfl⟩
    · have eq := Spec.agree g.2 (Spec.op m (on_keep h g hi hj) (off_keep h s))
        (signal_keep h g hx) e
      exact Or.inr (m.stop (valid h.2.2.2.2 hj) (valid h.2.2.2.2 s) eq).2
    · exact (no_double h g hi hj hk hl (e.symm ▸ alone a p R hx)).elim

omit g in
theorem indiv_cases (hz : m.indiv ((cons a p C R).vals m) z) :
    m.indiv (R.vals m) z ∨ ∃ i ∈ C.vals m, m.emit a i = z := by
  rcases at_cons.mp hz.1 with r | ⟨i,hi,j,hj,rfl⟩
  · exact Or.inl ⟨r,hz.2.1,fun x u y v => hz.2.2 x (off a p C u) y (off a p C v)⟩
  · have e := (hz.2.2 _ (alone a p R hi) _ (off a p C hj) rfl).resolve_left
      (m.active h.1 (valid h.2.2.2.1 hi))
    exact Or.inr ⟨i,hi,by rw [e,m.op_base]⟩

theorem recover_rest (hx : x ∈ C.vals m) :
    m.others ((cons a p C R).vals m) (m.emit a x) = R.vals m := by
  ext y
  rw [Model.others,mem_filter]
  constructor
  · rintro ⟨hy,e⟩
    rcases at_cons.mp hy with r | ⟨u,hu,v,hv,rfl⟩
    · exact r
    · exact (no_pair h g hx hu hv e).elim
  · exact fun hy => ⟨off a p C hy,on a p hx hy⟩

theorem recover_group (hx : x ∈ C.vals m) :
    m.group ((cons a p C R).vals m) (m.emit a x) = (C.vals m).image (m.emit a) := by
  ext y
  rw [Model.group,mem_filter,mem_image]
  constructor
  · rintro ⟨_,hy,ne⟩
    exact (indiv_cases h hy).resolve_left fun t => ne (on a p hx t.1)
  · rintro ⟨i,hi,rfl⟩
    exact ⟨alone a p R hi,pure h g hi,by
      simpa only [Model.op_base] using no_pair h g hx hi (neutral R m)⟩

theorem split_unique (hx : x ∈ C.vals m) (hy : y ∈ R.vals m)
    (hu : u ∈ C.vals m) (hv : v ∈ R.vals m)
    (e : m.op (m.emit a x) y = m.op (m.emit a u) v) : x = u ∧ y = v := by
  have yz := Spec.agree g.2 (on_keep h g hx hy) (on_keep h g hu hv) e
  subst v
  rw [m.comm _ y,m.comm _ y] at e
  exact ⟨m.emit_injective h.1 (m.cancel (valid h.2.2.2.2 hy) e),rfl⟩

end Forest
end TreeLaw.Generic
