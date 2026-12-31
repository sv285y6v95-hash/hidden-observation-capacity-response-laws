module

public import TreeLaw.Generic.Law
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
A rational expression can be evaluated a second time after changing the
activities. The denominators are required to be nonzero at both points.
Algebraic independence at the first point is exactly what makes the
second value a function of the first. We will only need substitutions
that set some activities to zero.
-/
@[expose] public section
noncomputable section
namespace TreeLaw.Generic
open Classical MvPolynomial

abbrev Free (S : Set ℝ) := AlgebraicIndependent ℚ ((↑) : S → ℝ)

def Spec (S : Set ℝ) (φ : ℝ → ℝ) (x y : ℝ) : Prop :=
  ∃ n d : MvPolynomial S ℚ,
    aeval ((↑) : S → ℝ) d ≠ 0 ∧ aeval (fun i : S => φ i) d ≠ 0 ∧
    x = aeval ((↑) : S → ℝ) n / aeval ((↑) : S → ℝ) d ∧
    y = aeval (fun i : S => φ i) n / aeval (fun i : S => φ i) d

namespace Spec
variable {S : Set ℝ} {φ : ℝ → ℝ} {a b x y u v : ℝ} {m : Model}

theorem unique (h : Free S) (s : Spec S φ x y) (t : Spec S φ x v) : y = v := by
  obtain ⟨n,d,h₁,h₂,rfl,rfl⟩ := s
  obtain ⟨p,q,g₁,g₂,e,rfl⟩ := t
  have pol : n*q = p*d := by
    apply (algebraicIndependent_iff_injective_aeval.mp h)
    simpa only [map_mul] using (div_eq_div_iff h₁ g₁).mp e
  rw [div_eq_div_iff h₂ g₂,← map_mul,← map_mul,pol]

theorem agree (h : Free S) (s : Spec S φ x y) (t : Spec S φ u v) (e : x = u) : y = v := by
  subst u
  exact unique h s t

theorem zero : Spec S φ 0 0 := ⟨0,1,by simp⟩
theorem one : Spec S φ 1 1 := ⟨1,1,by simp⟩
theorem var (h : a ∈ S) : Spec S φ a (φ a) := ⟨X ⟨a,h⟩,1,by simp⟩

theorem mul (s : Spec S φ x y) (t : Spec S φ u v) : Spec S φ (x*u) (y*v) := by
  obtain ⟨n,d,h₁,h₂,rfl,rfl⟩ := s
  obtain ⟨p,q,g₁,g₂,rfl,rfl⟩ := t
  exact ⟨n*p,d*q,by simp only [map_mul,mul_div_mul_comm,mul_ne_zero h₁ g₁,
    mul_ne_zero h₂ g₂,ne_eq,not_false_eq_true,and_self]⟩

theorem add (s : Spec S φ x y) (t : Spec S φ u v) : Spec S φ (x+u) (y+v) := by
  obtain ⟨n,d,h₁,h₂,rfl,rfl⟩ := s
  obtain ⟨p,q,g₁,g₂,rfl,rfl⟩ := t
  refine ⟨n*q+d*p,d*q,?_,?_,?_,?_⟩
  · rw [map_mul]; exact mul_ne_zero h₁ g₁
  · rw [map_mul]; exact mul_ne_zero h₂ g₂
  · rw [map_add,map_mul,map_mul,map_mul,div_add_div _ _ h₁ g₁]
  · rw [map_add,map_mul,map_mul,map_mul,div_add_div _ _ h₂ g₂]

theorem inv (s : Spec S φ x y) (hx : x ≠ 0) (hy : y ≠ 0) : Spec S φ x⁻¹ y⁻¹ := by
  obtain ⟨n,d,_,_,rfl,rfl⟩ := s
  exact ⟨d,n,fun e => hx (by rw [e,zero_div]),fun e => hy (by rw [e,zero_div]),
    inv_div ..,inv_div ..⟩

theorem base (m : Model) : Spec S φ m.base m.base := by
  cases m
  · exact zero
  · exact one

theorem op (m : Model) (s : Spec S φ x y) (t : Spec S φ u v) :
    Spec S φ (m.op x u) (m.op y v) := by
  cases m
  · exact s.add t
  · exact s.mul t

theorem emit (m : Model) (s : Spec S φ a b) (t : Spec S φ x y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : m.valid x) (hy : m.valid y) :
    Spec S φ (m.emit a x) (m.emit b y) := by
  have px := m.nonneg hx
  have py := m.nonneg hy
  cases m
  · simp only [Model.emit,div_eq_mul_inv]
    exact s.mul ((one.add t).inv (by positivity) (by positivity))
  · exact (one.add (s.mul t)).inv (by positivity) (by positivity)

end Spec
end TreeLaw.Generic
