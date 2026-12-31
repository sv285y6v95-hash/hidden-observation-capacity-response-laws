module

public import TreeLaw.Generic.Inverse
public import Mathlib.Algebra.AlgebraicCard
public import Mathlib.Algebra.MonoidAlgebra.Cardinal
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Analysis.Real.Cardinality

/-!
Why the minimum-size condition belongs in the theorem. A two-leaf
star with any two different positive activities has the same law as
a three-edge path with suitable new weights. This includes stars with
algebraically independent activities, in either response model.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace TreeLaw.Generic.Collision
open Forest

theorem fresh (S : Set ℝ) (fin : S.Finite) (x : ℝ) :
    ∃ y > x, y ∉ AM.closure S := by
  let : Finite S := fin
  have : Countable (Algebra.adjoin ℚ S) := by
    rw [Algebra.adjoin_eq_range]
    exact Set.countable_coe_iff.mpr
      (Set.countable_range (MvPolynomial.aeval ((↑) : S → ℝ) : MvPolynomial S ℚ → ℝ))
  have small : (AM.closure S).Countable := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    exact Algebraic.countable (Algebra.adjoin ℚ S) ℝ
  by_contra! bad
  have c := Cardinal.le_aleph0_iff_set_countable.mpr
    (small.mono (show Set.Ioi x ⊆ AM.closure S from fun _ hy => bad _ hy))
  rw [Cardinal.mk_Ioi_real] at c
  exact Cardinal.aleph0_lt_continuum.not_ge c

theorem pair_exists : ∃ a b : ℝ, 0 < a ∧ a < b ∧ Free {a,b} := by
  obtain ⟨a,ha,e⟩ := fresh ∅ Set.finite_empty 0
  have s : AM.Indep {a} := by simpa using ((AM.empty_indep.notMem_closure_iff (Set.mem_univ a)).mp e).1
  obtain ⟨b,hb,d⟩ := fresh {a} (Set.finite_singleton _) a
  have t := ((s.notMem_closure_iff (Set.mem_univ b)).mp d).1
  rw [Set.pair_comm] at t
  exact ⟨a,b,ha,hb,t⟩

def star (a b p q : ℝ) : Root :=
  ⟨1,cons a p nil (cons b q nil nil)⟩

def path (c d e r s t : ℝ) : Root :=
  ⟨1,cons c r (cons d s (cons e t nil nil) nil) nil⟩

variable {a b p q : ℝ}

theorem coordinates (m : Model) (ha : 0 < a) (hab : a < b) :
    ∃ c d e : ℝ, 0 < c ∧ 0 < d ∧ 0 < e ∧
      m.emit c m.base = m.op (m.emit a m.base) (m.emit b m.base) ∧
      m.emit c (m.emit d m.base) = m.emit a m.base ∧
      m.emit c (m.emit d (m.emit e m.base)) = m.emit b m.base := by
  have hb := ha.trans hab
  have gap := sub_pos.mpr hab
  cases m with
  | matching =>
    refine ⟨a+b,b/a,(b-a)*(b+a)/a^2,by positivity,by positivity,by positivity,?_⟩
    simp only [Model.emit,Model.base,Model.op,add_zero,div_one]
    refine ⟨trivial,?_,?_⟩ <;> field_simp
    ring
  | independent =>
    let c := a+b+a*b
    refine ⟨c,b*(1+a)/a,(b-a)*c/(a^2*(1+b)),by unfold c; positivity,by positivity,
      by unfold c; positivity,?_⟩
    simp only [Model.emit,Model.base,Model.op,mul_one,c]
    constructor
    · rw [← mul_inv]
      congr 1
      ring
    constructor <;> congr 2 <;> field_simp <;> ring

theorem path_law (m : Model) (ha : 0 < a) (hab : a < b)
    (hp : 0 < p) (up : p < 1) (hq : 0 < q) (uq : q < 1) :
    ∃ V : Root, V.sound m ∧ V.order = 4 ∧
      (star a b p q).law m = V.law m := by
  obtain ⟨c,d,e,hc,hd,he,ec,ed,ee⟩ := coordinates m ha hab
  let r := p + (1-p)*q
  let w := p*(1-q) + (1-p)*q
  have pp := sub_pos.mpr up
  have qq := sub_pos.mpr uq
  have hr : 0 < r := by unfold r; positivity
  have ur : r < 1 := by unfold r; nlinarith [mul_pos pp qq]
  have hw : 0 < w := by unfold w; positivity
  have uw : w < r := by unfold w r; nlinarith [mul_pos hp hq]
  have tw : (1-p)*q < w := by unfold w; linarith [mul_pos hp qq]
  let V := path c d e r (w/r) ((1-p)*q/w)
  have hs : (star a b p q).sound m := ⟨one_pos,fun _ => rfl,ha,hp,up,trivial,
    ha.trans hab,hq,uq,trivial,trivial⟩
  have hv : V.sound m := ⟨one_pos,fun _ => rfl,hc,hr,ur,⟨hd,div_pos hw hr,
    (div_lt_one hr).mpr uw,⟨he,div_pos (mul_pos pp hq) hw,(div_lt_one hw).mpr tw,
    trivial,trivial⟩,trivial⟩,trivial⟩
  refine ⟨V,hv,rfl,?_⟩
  funext z
  rw [Root.law,Root.law,sampled_law hs.2.2 hs.2.1,sampled_law hv.2.2 hv.2.1]
  have equal (f : ℝ → ℝ) : (star a b p q).branches.avg m f = V.branches.avg m f := by
    simp only [star,V,path,avg,Model.op_base,ec,ed,ee]
    field_simp
    unfold w r
    ring
  exact equal (fun y => if Model.read 1 y = z then 1 else 0)

/-- Even an algebraically independent star has a larger competitor.
    The activity lower bound does not confer unrestricted uniqueness. -/
theorem larger_competitor (m : Model) :
    ∃ U V : Root, U.sound m ∧ V.sound m ∧ U.generic ∧ U.order = 3 ∧ V.order = 4 ∧
      U.law m = V.law m ∧ ¬ V.generic := by
  obtain ⟨a,b,ha,hab,free⟩ := pair_exists
  have hp : (0 : ℝ) < 1/2 := by norm_num
  have up : (1 : ℝ)/2 < 1 := by norm_num
  let U := star a b (1/2) (1/2)
  obtain ⟨V,hv,size,eq⟩ := path_law m ha hab hp up hp up
  have hu : U.sound m := ⟨one_pos,fun _ => rfl,ha,hp,up,trivial,ha.trans hab,hp,up,trivial,trivial⟩
  have gu : U.generic := by
    apply U.branches.regular_iff.mp
    have e : U.branches.params = {a,b} := by ext; simp [U,star,params,acts]
    exact ⟨by simp [U,star,acts,hab.ne],by rwa [e]⟩
  refine ⟨U,V,hu,hv,gu,rfl,size,eq,fun gv => ?_⟩
  have le := (Root.minimal_law hv hu gv eq.symm).1
  have three : U.order = 3 := rfl
  omega

end TreeLaw.Generic.Collision
