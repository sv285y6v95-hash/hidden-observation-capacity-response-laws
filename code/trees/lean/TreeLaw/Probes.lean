module

public import TreeLaw.Inverse
public import Mathlib.Data.Nat.Fib.Basic

/-! Arithmetic of unlabelled probes, plus uniqueness of a finite triangular mixture. -/
@[expose] public section
namespace TreeLaw.Probes

def MRange (c a b : ℕ) := b ≤ a ∧ b ≤ c ∧ (b = 0 → a ≤ c)
def IRange (c a b : ℕ) := b ≤ a ∧ a ≤ 2*b ∧ b ≤ 2*c

lemma matching_lt {c d a b A B : ℕ} (hd : 0 < d) (co : Nat.Coprime c d)
    (h : MRange c a b) (k : MRange c A B)
    (e : c*a + d*b = c*A + d*B) : ¬ b < B := by
  intro lt
  have dvd : c ∣ B-b := by
    apply co.dvd_of_dvd_mul_left
    rw [Nat.mul_sub,show d*B-d*b=c*a-c*A by omega]
    exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
  have bound := Nat.le_of_dvd (by omega : 0 < B-b) dvd
  obtain ⟨_,_,hz⟩ := h
  obtain ⟨ha,hb,_⟩ := k
  have z : b=0 := by omega
  have le : a ≤ A := by specialize hz z; omega
  have := Nat.mul_le_mul_left c le
  have := Nat.mul_lt_mul_of_pos_left lt hd
  omega

theorem path_peak {m a b A B : ℕ} (hm : 0 < m)
    (h : MRange (Nat.fib (m+1)) a b) (k : MRange (Nat.fib (m+1)) A B)
    (e : Nat.fib (m+1)*a + Nat.fib m*b = Nat.fib (m+1)*A + Nat.fib m*B) :
    a = A ∧ b = B := by
  have co := (Nat.fib_coprime_fib_succ m).symm
  have hd := Nat.fib_pos.mpr hm
  have u := matching_lt hd co h k e
  have v := matching_lt hd co k h e.symm
  have w : b = B := by omega
  subst B
  exact ⟨Nat.eq_of_mul_eq_mul_left (Nat.fib_pos.mpr (Nat.succ_pos m))
    (Nat.add_right_cancel e),rfl⟩

def path (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => a+b
  | j+2 => path a b j + path a b (j+1)

theorem path_eval (a b n : ℕ) :
    path a b n = Nat.fib (n+1)*a + Nat.fib n*b := by
  induction n using Nat.twoStepInduction with
  | zero => simp [path]
  | one => simp [path]
  | more n ih jh =>
    rw [path,ih,jh, Nat.fib_add_two (n:=n+1),Nat.fib_add_two (n:=n)]
    ring

lemma independent_lt {c a b A B : ℕ} (h : IRange c a b) (k : IRange c A B)
    (e : c*a + b = c*A + B) : ¬ a < A := by
  intro lt
  have d := Nat.mul_le_mul_left c lt
  rw [Nat.mul_succ] at d
  unfold IRange at *
  omega

theorem star_peak {c a b A B : ℕ} (h : IRange c a b) (k : IRange c A B)
    (e : c*a+b=c*A+B) : a=A ∧ b=B := by
  have u := independent_lt h k e
  have v := independent_lt k h e.symm
  have w : a=A := by omega
  subst A
  exact ⟨rfl,Nat.add_left_cancel e⟩

/-- If all columns have distinct largest output values with nonzero mass,
the whole input distribution is determined. Other output values may collide. -/
theorem triangular {α : Type} (points : Finset α) (peak : α → ℕ)
    (K : α → ℕ → ℚ) (injective : Set.InjOn peak (↑points))
    (positive : ∀ x ∈ points, K x (peak x) ≠ 0)
    (bounded : ∀ x ∈ points, ∀ n > peak x, K x n = 0)
    (f g : α → ℚ)
    (observed : ∀ n, ∑ x ∈ points, f x * K x n = ∑ x ∈ points, g x * K x n) :
    ∀ x ∈ points, f x = g x := by
  classical
  intro x hx
  by_contra h
  let bad := points.filter (fun y => f y ≠ g y)
  have ne : bad.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx,h⟩⟩
  obtain ⟨y,hy,maximal⟩ := Finset.exists_max_image bad peak ne
  obtain ⟨hy',neq⟩ := Finset.mem_filter.mp hy
  have zero := sub_eq_zero.mpr (observed (peak y))
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem y hy'] at zero
  · rw [←sub_mul] at zero
    exact mul_ne_zero (sub_ne_zero.mpr neq) (positive y hy') zero
  · intro z hz dif
    by_cases ok : f z=g z
    · rw [ok,sub_self]
    · have le := maximal z (Finset.mem_filter.mpr ⟨hz,ok⟩)
      have ne' : peak z ≠ peak y := fun e => dif (injective hz hy' e)
      rw [bounded z hz _ (lt_of_le_of_ne le ne')]
      simp
end TreeLaw.Probes
