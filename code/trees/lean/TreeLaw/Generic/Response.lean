module

public import TreeLaw.Generic.Partition

/-!
The partition calculation. The factors u below contain all parts of
the thinned forest disconnected from the root. They are strictly
positive and cancel in each response, for each mask individually.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace TreeLaw.Generic.Forest
variable {F : Forest} {m : Model} {b : ℝ}

theorem matching_Z (hf : F.sound) (l : F.Masks) :
    ∃ u : ℝ, 0 < u ∧ F.Z .matching l false = u ∧
      F.Z .matching l true = u * (1 + F.msg .matching l) := by
  induction F with
  | nil => exact ⟨1,one_pos,Z_nil ..,by rw [Z_nil]; simp [msg,Model.base]⟩
  | cons a p C R ih jh =>
    obtain ⟨d,c,r⟩ := l
    obtain ⟨u,hu,cu,cv⟩ := ih hf.2.2.2.1 c
    obtain ⟨v,hv,ru,rv⟩ := jh hf.2.2.2.2 r
    have hc : 0 ≤ C.msg .matching c := valid hf.2.2.2.1 (msg_mem C .matching c)
    change ∃ w : ℝ, 0 < w ∧ (cons a p C R).Z .matching (bits a p d c r) false = w ∧
      (cons a p C R).Z .matching (bits a p d c r) true =
        w * (1 + (cons a p C R).msg .matching (bits a p d c r))
    cases d
    · refine ⟨u*v,mul_pos hu hv,?_⟩
      simp [Z_bits,child,siblings,localFactor,cu,rv,ru,mul_assoc]
    · refine ⟨u*(1+C.msg .matching c)*v,by positivity,?_⟩
      simp [Z_bits,child,siblings,localFactor,cu,cv,rv,ru,Model.emit,Model.op]
      field_simp
      ring

theorem independent_Z (hf : F.sound) (l : F.Masks) :
    ∃ u : ℝ, 0 < u ∧ F.Z .independent l true = u ∧
      F.Z .independent l false = u * F.msg .independent l := by
  induction F with
  | nil => exact ⟨1,one_pos,Z_nil ..,by rw [Z_nil]; simp [msg,Model.base]⟩
  | cons a p C R ih jh =>
    obtain ⟨d,c,r⟩ := l
    obtain ⟨u,hu,cu,cv⟩ := ih hf.2.2.2.1 c
    obtain ⟨v,hv,ru,rv⟩ := jh hf.2.2.2.2 r
    have hc : 0 < C.msg .independent c := (valid hf.2.2.2.1 (msg_mem C .independent c)).1
    have ha : 0 < a := hf.1
    change ∃ w : ℝ, 0 < w ∧ (cons a p C R).Z .independent (bits a p d c r) true = w ∧
      (cons a p C R).Z .independent (bits a p d c r) false =
        w * (cons a p C R).msg .independent (bits a p d c r)
    cases d
    · refine ⟨u*v,mul_pos hu hv,?_⟩
      simp [Z_bits,child,siblings,localFactor,cu,rv,ru,mul_assoc]
    · refine ⟨u*(1+a*C.msg .independent c)*v,by positivity,?_⟩
      simp [Z_bits,child,siblings,localFactor,cu,cv,rv,ru,Model.emit,Model.op]
      constructor
      · ring
      · field_simp

theorem partition_read (hf : F.sound) (scale : m = .matching → b = 1) (l : F.Masks) :
    F.ratio m b l = Model.read b (F.msg m l) := by
  cases m with
  | matching =>
    obtain ⟨u,hu,s,t⟩ := matching_Z hf l
    rw [ratio,s,t,scale rfl,Model.read,one_mul]
    simpa using (mul_div_mul_left 1 (1 + F.msg .matching l) hu.ne')
  | independent =>
    obtain ⟨u,hu,s,t⟩ := independent_Z hf l
    rw [ratio,s,t,Model.read]
    have e : u + b * (u * F.msg .independent l) = u * (1 + b * F.msg .independent l) := by ring
    rw [e,← one_div]
    simpa only [mul_one] using (mul_div_mul_left 1 (1 + b * F.msg .independent l) hu.ne')

def observed (F : Forest) (m : Model) (b z : ℝ) :=
  ∑ l, if F.ratio m b l = z then F.chance l else 0

theorem sampled_law (hf : F.sound) (scale : m = .matching → b = 1) (z : ℝ) :
    F.observed m b z = F.atoms m b z := by
  rw [observed,atoms,← sample_avg]
  apply sum_congr rfl
  intro l _
  rw [partition_read hf scale]
  simp

end TreeLaw.Generic.Forest
