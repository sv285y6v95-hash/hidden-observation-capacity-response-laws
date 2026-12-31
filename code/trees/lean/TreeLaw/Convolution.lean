module

public import TreeLaw.Coding
/-! Convolution of actual trials is multiplication of their scaled polynomials. -/
@[expose] public section
noncomputable section
namespace TreeLaw.Trials
open Polynomial
variable (s : Code)

def mix (m : Bag) : Bag := Multiset.replicate m.card 0 + m + m
def term (b : ℕ) (x : ℚ) := C (s.L ^ idx s x) * X ^ (b-idx s x)
def raw (b : ℕ) (m : Bag) := (m.map (term s b)).sum

theorem mix_step (m n : Bag) : step m n = cross (mix m) n := by
  have rep (k : ℕ) : cross (Multiset.replicate k 0) n = k • n := by
    induction k with
    | zero => simp [cross]
    | succ k ih =>
      unfold cross at *
      rw [Multiset.replicate_succ,Multiset.cons_bind,ih,succ_nsmul]
      simp [add_comm]
  unfold step cross mix
  rw [Multiset.add_bind,Multiset.add_bind]
  exact congrArg (fun a => a + cross m n + cross m n) (rep m.card).symm

theorem grid_mix {m : Bag} (h : Fit s m) : Grid s s.D (mix m) := by
  intro q hq
  simp only [mix,Multiset.mem_add,Multiset.mem_replicate] at hq
  rcases hq with ((⟨_,rfl⟩|a)|a)
  · simp [idx]
  · exact h.2.1 q a
  · exact h.2.1 q a

theorem grid_cross {a b : ℕ} {m n : Bag} (h : Grid s a m) (k : Grid s b n) :
    Grid s (a+b) (cross m n) := by
  intro z hz
  obtain ⟨x,hx,hz⟩ := Multiset.mem_bind.mp hz
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hz
  obtain ⟨u,i⟩ := h x hx
  obtain ⟨v,j⟩ := k y hy
  rw [idx_add s u v,Nat.cast_add,u,v,mul_add]
  exact ⟨rfl,Nat.add_le_add i j⟩

lemma monomial_cross {a b : ℕ} {m n : Bag} (h : Grid s a m) (k : Grid s b n)
    {x y : ℚ} (hx : x ∈ m) (hy : y ∈ n) :
    term s (a+b) (x+y) = term s a x * term s b y := by
  obtain ⟨u,i⟩ := h x hx
  obtain ⟨v,j⟩ := k y hy
  unfold term
  rw [idx_add s u v,show a+b-(idx s x+idx s y)=a-idx s x+(b-idx s y) by omega,
      pow_add,pow_add,map_mul]
  ring

theorem raw_cross {a b : ℕ} {m n : Bag} (h : Grid s a m) (k : Grid s b n) :
    raw s (a+b) (cross m n) = raw s a m * raw s b n := by
  unfold raw cross
  rw [Multiset.map_bind,Multiset.sum_bind,← Multiset.sum_map_mul_right]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro x hx
  rw [Multiset.map_map,← Multiset.sum_map_mul_left]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  exact fun _ hy => monomial_cross s h k hx hy

lemma raw_at {b : ℕ} {m : Bag} (h : Grid s b m) (i : ℕ) :
    (raw s b m).coeff i = if i ≤ b then
      (m.count (val s (b-i)) : ℤ) * s.L ^ (b-i) else 0 := by
  induction m using Multiset.induction_on with
  | empty => simp [raw]
  | cons x m ih =>
    obtain ⟨hx,hb⟩ := h x (by simp)
    specialize ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    rw [show raw s b (x ::ₘ m) = term s b x + raw s b m by simp [raw],coeff_add,
        term,coeff_C_mul_X_pow,ih,Multiset.count_cons]
    simp only [value_iff s hx]
    by_cases t : i ≤ b
    · rw [ite_eq_left t,ite_eq_left t]
      by_cases u : i=b-idx s x
      · have e : b-i=idx s x := by omega
        rw [ite_eq_left u,ite_eq_left e,e]
        push_cast
        ring
      · rw [ite_eq_right u,ite_eq_right (by omega : b-i ≠ idx s x)]
        simp
    · rw [ite_eq_right t,ite_eq_right t,ite_eq_right (by omega : i ≠ b-idx s x),add_zero]

theorem raw_mix {m : Bag} (h : Fit s m) :
    raw s s.D (mix m) = C (m.card:ℤ) * s.factor (weights s m) := by
  ext i
  rw [raw_at s (grid_mix s h),coeff_C_mul,Code.coefficient,mix,Multiset.count_add,
      Multiset.count_add,Multiset.count_replicate]
  rcases lt_trichotomy i s.D with lt|eq|gt
  · have nz : val s (s.D-i) ≠ 0 :=
      (div_pos (by exact_mod_cast Nat.sub_pos_of_lt lt) (denpos s)).ne'
    rw [ite_eq_left lt.le,ite_eq_left lt,ite_eq_right lt.ne,ite_eq_right nz.symm,weights,
      ite_eq_left lt,show s.L ^ (s.D-i) = s.L ^ (s.D-i-1)*s.L by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ s.D-i)]]
    push_cast
    have u := scaling s h
    -- Keep the final L separate from its powers.
    generalize s.L ^ (s.D-i-1) = r
    nth_rw 1 [←u]
    ring
  · subst i
    have hn : 0 ∉ m := fun hm => (h.1.support 0 hm).1.false
    simp [val,Multiset.count_eq_zero.mpr hn]
  · simp [gt.not_ge,gt.not_gt,gt.ne']

def signed (m : Bag) := s.factor (weights s m)
def polynomial (xs : List Bag) := (xs.map (signed s)).prod

theorem raw_forest {xs : List Bag} (h : ∀ m ∈ xs, Fit s m) :
    Grid s (xs.length*s.D) (forest xs) ∧
    raw s (xs.length*s.D) (forest xs) = C (mass xs:ℤ) * polynomial s xs := by
  induction xs with
  | nil => simp [Grid,raw,term,idx,forest,mass,polynomial]
  | cons m xs ih =>
    have u := h m (by simp)
    obtain ⟨f,g⟩ := ih (fun t ht => h t (by simp [ht]))
    rw [List.length_cons,Nat.succ_mul,add_comm (xs.length*s.D),forest,mix_step]
    refine ⟨grid_cross s (grid_mix s u) f,?_⟩
    rw [raw_cross s (grid_mix s u) f,raw_mix s u,g,
      show mass (m::xs)=m.card*mass xs by simp [mass],
      show polynomial s (m::xs)=s.factor (weights s m)*polynomial s xs by rfl,
      Nat.cast_mul,map_mul]
    ring
end TreeLaw.Trials
