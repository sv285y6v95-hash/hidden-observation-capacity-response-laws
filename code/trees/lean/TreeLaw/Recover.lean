module

public import TreeLaw.Convolution
/-! Main theorem for the ternary deletion experiment. -/
@[expose] public section
noncomputable section
namespace TreeLaw.Trials
open Polynomial
variable (s : Code)

theorem same_product {xs ys : List Bag} (a : ∀ m ∈ xs, Fit s m) (b : ∀ m ∈ ys, Fit s m)
    (e : Equal (observe xs) (observe ys)) : polynomial s xs = polynomial s ys := by
  have eq := recover_sum e
  have h : ∀ m ∈ xs, Valid m := fun m hm => (a m hm).1
  have k : ∀ m ∈ ys, Valid m := fun m hm => (b m hm).1
  have d := degree_seen h k eq
  have u (r : ℕ) (m : Bag) (i : ℕ) :
      raw s i (r • m) = (r : ℤ[X]) * raw s i m := by
    rw [raw,Multiset.map_nsmul,Multiset.sum_nsmul,nsmul_eq_mul]
    rfl
  have f := congrArg (raw s (ys.length*s.D)) eq
  rw [u,u,←d,(raw_forest s a).2,d,(raw_forest s b).2,forest_card,forest_card,d] at f
  have x := odd_positive (mass_odd h)
  have y := odd_positive (mass_odd k)
  let v := (3:ℤ[X])^ys.length * (mass xs:ℤ[X]) * (mass ys:ℤ[X])
  have nz : v ≠ 0 := mul_ne_zero (mul_ne_zero
    (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr x.ne')) (Nat.cast_ne_zero.mpr y.ne')
  simp only [C_eq_natCast,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at f
  apply mul_left_cancel₀ nz
  unfold v
  calc
    _ = 3^ys.length * (mass ys : ℤ[X]) * (mass xs * polynomial s xs) := by ring
    _ = _ := by rw [f]; ring

theorem split {xs ys : List Bag} (a : ∀ m ∈ xs, Valid m) (b : ∀ m ∈ ys, Valid m)
    (e : Equal (observe xs) (observe ys)) : Multiset.Rel Equal (↑xs) (↑ys) := by
  obtain ⟨c,t⟩ := choose_code (xs++ys) (by
    intro m hm
    rcases List.mem_append.mp hm with ha|hb
    · exact a m ha
    · exact b m hb)
  have A : ∀ m ∈ xs, Fit c m := fun m h => t m (List.mem_append.mpr (.inl h))
  have B : ∀ m ∈ ys, Fit c m := fun m h => t m (List.mem_append.mpr (.inr h))
  have eq : ((xs:Multiset Bag).map (signed c)).prod =
      ((ys:Multiset Bag).map (signed c)).prod := by
    simpa only [Multiset.map_coe,Multiset.prod_coe,polynomial] using same_product c A B e
  have rel := UniqueFactorizationMonoid.factors_unique (h := Associated.of_eq eq)
    (by intro z hz
        obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hz
        exact child_irreducible c (A x (Multiset.mem_coe.mp hx)))
    (by intro z hz
        obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hz
        exact child_irreducible c (B y (Multiset.mem_coe.mp hy)))
  rw [Multiset.rel_map] at rel
  exact rel.mono (fun m hm n hn => recover_child c (A m (Multiset.mem_coe.mp hm))
    (B n (Multiset.mem_coe.mp hn)))

/-- The fixed root is always present. Every other vertex is retained with
probability two thirds. Equality of exact normalized histograms of the matching
response implies equality after forgetting every sibling order. -/
theorem identify {h : ℕ} (t u : Plant h) (e : Equal (run t) (run u)) : shape t = shape u := by
  induction h with
  | zero => exact (show Empty from t).elim
  | succ h ih =>
    change List (Plant h) at t u
    change Equal (observe (t.map (@run h))) (observe (u.map (@run h))) at e
    have ok (xs : List (Plant h)) : ∀ m ∈ xs.map (@run h), Valid m := by
      intro m hm
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hm
      exact valid_run v
    have rel := split (ok t) (ok u) e
    rw [← Multiset.map_coe,← Multiset.map_coe,Multiset.rel_map] at rel
    change (↑(t.map (@shape h)) : Multiset (Shape h)) = ↑(u.map (@shape h))
    rw [← Multiset.map_coe,← Multiset.map_coe,← Multiset.rel_eq,Multiset.rel_map]
    exact rel.mono (fun x _ y _ => ih x y)
end TreeLaw.Trials
