import Std
/-! Nonvanishing of the two-dimensional leading matching transfer.
    The written word acts on the right end first. All arithmetic is integral.
    A scalar factor differing from zero may be discarded at each stage. -/
namespace Rotor.Matching
abbrev V := Int × Int
def total (z : V) : Int := z.1 + z.2
def mul (s : Int) (z : V) : V := (s*z.1, s*z.2)
inductive Gate where | reset | u | j | p
  deriving DecidableEq, Repr

def act : Gate → V → V
| .reset, (x,y) => (x+y,0)
| .u, (x,y) => (x-y,-4*(x+y))
| .j, (x,y) => (5*x+3*y,-4*(x+y))
| .p, (x,y) => (y,2*(x+y))

def eval : List Gate → V
| [] => (1,0)
| g::w => act g (eval w)

def Only : List Gate → Prop
| [] => True
| .p::w | .reset::w => Only w
| _ => False

def Legal : List Gate → Prop
| [] => True
| .p::w => Only w
| _::w => Legal w

def Cycle (x y : Int) : Prop :=
  (x%2=1 ∧ y%8=0) ∨ (x%4=0 ∧ y%2=1) ∨
  (x%2=1 ∧ (y-2*x)%8=0) ∨ (x%2=1 ∧ (x+y)%4=0)

def Scaled (P : Int → Int → Prop) (v : V) : Prop :=
  ∃ s x y : Int, s ≠ 0 ∧ v = (s*x,s*y) ∧ P x y

def Ready (x y : Int) : Prop := (x-y)%4 ≠ 0

theorem scaling (a : Gate) (s : Int) (v : V) :
    act a (mul s v) = mul s (act a v) := by
  rcases v with ⟨x,y⟩
  cases a <;> simp [act,mul] <;> grind

theorem cycle_step (v : V) (hv : Scaled Cycle v) :
    Scaled Cycle (act .p v) := by
  obtain ⟨s,x,y,hs,rfl,h⟩ := hv
  rcases h with h|h|h|h
  · refine ⟨s*2,y/2,x+y,Int.mul_ne_zero hs (by decide),?_,Or.inr (Or.inl ?_)⟩
    · have hy : y = 2*(y/2) := by omega
      simp [act]
      constructor <;> grind
    · omega
  · exact ⟨s,y,2*(x+y),hs,by simp [act]; grind,Or.inr (Or.inr (Or.inl (by omega)))⟩
  · refine ⟨s*2,y/2,x+y,Int.mul_ne_zero hs (by decide),?_,Or.inr (Or.inr (Or.inr ?_))⟩
    · have hy : y = 2*(y/2) := by omega
      simp [act]
      constructor <;> grind
    · omega
  · exact ⟨s,y,2*(x+y),hs,by simp [act]; grind,Or.inl (by omega)⟩

theorem pure (w : List Gate) (h : Only w) :
    Scaled Cycle (eval w) ∧ 0 ≤ (eval w).1 ∧ 0 ≤ (eval w).2 ∧ 0 < total (eval w) := by
  induction w with
  | nil => exact ⟨⟨1,1,0,by decide,rfl,Or.inl (by decide)⟩,by decide,by decide,by decide⟩
  | cons a w ih =>
    cases a with
    | u | j => contradiction
    | p =>
      obtain ⟨c,hu,hv,hm⟩ := ih h
      exact ⟨cycle_step _ c,hv,by simp [eval,act]; omega,
        by simp [eval,act,total] at *; omega⟩
    | reset =>
      obtain ⟨_,_,_,hm⟩ := ih h
      unfold total at hm
      refine ⟨⟨total (eval w),1,0,by unfold total; omega,?_,Or.inl (by decide)⟩,?_,?_,?_⟩ <;>
        simp [eval,act,total] <;> omega

theorem survive (a : Gate) (ha : a=.u ∨ a=.j)
    (v : V) (hv : Scaled Ready v) :
    Scaled Ready (act a v) ∧ total (act a v) ≠ 0 := by
  obtain ⟨s,x,y,hs,rfl,h⟩ := hv
  change Scaled Ready (act a (mul s (x,y))) ∧ total (act a (mul s (x,y))) ≠ 0
  rw [scaling]
  unfold Ready at h
  have main (u : Int) (hu : u%4 ≠ 0) :
      Scaled Ready (mul s (u,-4*(x+y))) ∧ total (mul s (u,-4*(x+y))) ≠ 0 := by
    refine ⟨⟨s,u,-4*(x+y),hs,rfl,by unfold Ready; omega⟩,?_⟩
    simp only [mul,total,← Int.mul_add]
    exact Int.mul_ne_zero hs (by omega)
  rcases ha with rfl|rfl
  · exact main (x-y) h
  · exact main (5*x+3*y) (by omega)

theorem safe (w : List Gate) (h : Legal w) :
    Scaled Ready (eval w) ∧ total (eval w) ≠ 0 := by
  induction w with
  | nil => exact ⟨⟨1,1,0,by decide,rfl,by unfold Ready; decide⟩,by decide⟩
  | cons a w ih =>
    cases a with
    | u => exact survive .u (Or.inl rfl) _ (ih h).1
    | j => exact survive .j (Or.inr rfl) _ (ih h).1
    | reset =>
      have p := (ih h).2
      exact ⟨⟨total (eval w),1,0,p,by simp [act,eval,total],by unfold Ready; decide⟩,
        by simpa [act,eval,total] using p⟩
    | p =>
      obtain ⟨⟨s,x,y,hs,hz,hc⟩,_,_,hm⟩ := pure (.p::w) h
      exact ⟨⟨s,x,y,hs,hz,by unfold Cycle at hc; unfold Ready; omega⟩,by omega⟩

theorem nonvanishing (w : List Gate) (h : Legal w) : total (eval w) ≠ 0 :=
  (safe w h).2

def weighted : List (Int × Gate) → V
| [] => (1,0)
| (c,a)::tail => mul c (act a (weighted tail))

theorem weighted_nonvanishing (w : List (Int × Gate)) (h : Legal (w.map Prod.snd))
    (nz : ∀ e ∈ w, e.1 ≠ 0) : total (weighted w) ≠ 0 := by
  have sf (t : List (Int × Gate)) (nt : ∀ e ∈ t, e.1 ≠ 0) :
      ∃ q : Int, q ≠ 0 ∧ weighted t = mul q (eval (t.map Prod.snd)) := by
    induction t with
    | nil => exact ⟨1,by decide,by decide⟩
    | cons b t ih =>
      rcases b with ⟨c,a⟩
      obtain ⟨s,hs,ht⟩ := ih (by intro e he; exact nt e (by simp [he]))
      refine ⟨c*s,Int.mul_ne_zero (nt (c,a) (by simp)) hs,?_⟩
      rw [weighted,ht,scaling]
      simp [eval,mul,Int.mul_assoc]
  obtain ⟨s,hs,hx⟩ := sf w nz
  rw [hx]
  simp only [total,mul,← Int.mul_add]
  exact Int.mul_ne_zero hs (nonvanishing _ h)

end Rotor.Matching
