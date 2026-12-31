module

public import TreeLaw.Capacity.Window

/-!
The critical-window lower bound for every input array. No moment
convergence assumption is made: the required binomial moments are
computed from the distribution of the actual decoder errors.
-/
@[expose] public section
noncomputable section
open Classical Finset Real Filter Topology Asymptotics
namespace TreeLaw.Capacity

theorem scaled_choose (j : ℕ) :
    Tendsto (fun n : ℕ => (n.choose j : ℝ) / (n : ℝ)^j) atTop
      (𝓝 (1 / (j.factorial : ℝ))) := by
  have nz : ∀ᶠ n : ℕ in atTop, (n : ℝ)^j ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    positivity
  have raw := ((isEquivalent_iff_tendsto_one nz).mp
    (isEquivalent_descFactorial j)).div_const (j.factorial : ℝ)
  refine raw.congr' (Eventually.of_forall fun n => ?_)
  simp only [Pi.div_apply,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  have ne : (j.factorial : ℝ) ≠ 0 := by positivity
  rw [mul_div_assoc, mul_div_cancel_left₀ _ ne]

theorem center_identity (m u v w : ℝ) (hm : 0 < m) (j : ℕ) :
    exp (-u * (j*v) + w) = (exp (-(u*v - log m)))^j * exp w / m^j := by
  have e : -u * (j*v) + w = j * (-(u*v - log m)) + w - j * log m := by ring
  rw [e,exp_sub,exp_add,exp_natCast_mul,exp_natCast_mul,exp_log hm]

variable {V : ℕ → Type} [∀ i, Fintype (V i)] {d r : ℕ}
  {A : ∀ i, Setting (V i) d r} {N : ℕ → ℕ} {α c : ℝ}

namespace Window
variable (W : Window A N α c)
include W

theorem centered (j : ℕ) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun i => (A i).mainTerm (N i) j (e i)) atTop
      (𝓝 ((exp (-c)/2)^j / j.factorial)) := by
  have C := (scaled_choose j).comp W.edges_grow
  have t := (C.mul ((W.limit.neg.rexp).pow j)).mul he.rexp
  have s := t.mul_const ((1/2:ℝ)^j)
  rw [exp_zero,mul_one,show 1 / (j.factorial:ℝ) * exp (-c)^j * (1/2:ℝ)^j =
      (exp (-c)/2)^j / j.factorial by rw [div_pow,div_pow]; ring] at s
  refine s.congr' (Eventually.of_forall fun i => ?_)
  dsimp only [Function.comp_apply,Setting.mainTerm]
  have hm : 0 < (Fintype.card (Edge (V i) d) : ℝ) := by
    rw [edges]
    exact_mod_cast Nat.choose_pos (A i).size
  rw [center_identity _ _ _ _ hm]
  ring

theorem moment_limit (j : ℕ) :
    Tendsto (fun i => Void.binomial ((A i).weight (N i)) (Fintype.card (Edge (V i) d)) j)
      atTop (𝓝 ((exp (-c)/2)^j / j.factorial)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (W.centered j (W.lower_zero j))
    (W.centered j (W.upper_zero j))
  · exact (W.small j).mono fun i h => ((A i).moments (N i) j h).1
  · exact (W.small j).mono fun i h => ((A i).moments (N i) j h).2

theorem void_limit :
    Tendsto (fun i => (A i).weight (N i) 0) atTop (𝓝 (exp (-(exp (-c)/2)))) :=
  Void.binomial_to_void (fun i => (A i).weight (N i))
    (fun i => Fintype.card (Edge (V i) d)) (exp (-c)/2)
    (fun _ _ => (Dist.pr_mem _ _).1) W.moment_limit

theorem achievable (G : ∀ i, Flags (V i) d) :
    Tendsto (fun i => (A i).success (N i) (G i)) atTop (𝓝 (exp (-(exp (-c)/2)))) :=
  W.void_limit.congr' (Eventually.of_forall fun i => ((A i).exact_success _ _).symm)

theorem direct_window {Q : ℕ → ℕ}
    (space : ∀ᶠ i in atTop, letters (Fintype.card (V i)) d r ≤ Q i) :
    (∀ᶠ i in atTop, Nonempty (Letter (V i) d r ↪ Fin (Q i))) ∧
    ∀ G : ∀ i, Flags (V i) d,
      Tendsto (fun i => (A i).success (N i) (G i)) atTop (𝓝 (exp (-(exp (-c)/2)))) :=
  ⟨space.mono fun _ h => fits h,W.achievable⟩

end Window
end TreeLaw.Capacity
