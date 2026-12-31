import Std
/-! Histogram equality for adaptive bit queries, including complete transcripts.
    The visible input, public labels, previous samples and private coins can all
    be fixed before choosing this (otherwise arbitrary) finite decision tree. -/
namespace Rotor.Parity
abbrev Bits := Nat → Bool
def put (x : Bits) (i : Nat) (a : Bool) : Bits := fun j => if i=j then a else x j

theorem commute (x : Bits) (i j : Nat) (hi : i ≠ j) (a b : Bool) :
    put (put x i a) j b = put (put x j b) i a := by
  funext k
  simp only [put]
  split <;> split <;> grind

def alt : List Nat → (Bits → Int) → Bits → Int
| [],f,x => f x
| i::t,f,x => alt t f (put x i false) - alt t f (put x i true)

/-- Count assignments of the given XOR with the event holding at the leaf. -/
def count : List Nat → (Bits → Bool) → Bool → Bits → Nat
| [],f,b,x => if b=false ∧ f x = true then 1 else 0
| i::t,f,b,x => count t f b (put x i false) + count t f (!b) (put x i true)

def ind (f : Bits → Bool) (x : Bits) : Int := if f x then 1 else 0

theorem histogram (t : List Nat) (f : Bits → Bool) (x : Bits) :
    alt t (ind f) x = (count t f false x : Int) - count t f true x := by
  induction t generalizing x with
  | nil => cases h : f x <;> simp [alt,ind,count,h]
  | cons i t ih => simp only [alt,ih,count,Bool.not_false,Bool.not_true]; omega

theorem parity_mass (i : Nat) (t : List Nat) (b : Bool) (x : Bits) :
    count (i::t) (fun _ => true) b x = 2^t.length := by
  induction t generalizing i b x with
  | nil => cases b <;> rfl
  | cons j t ih =>
    rw [count,ih,ih,List.length_cons,Nat.pow_succ]
    omega

theorem reorder {s t : List Nat} (h : s.Perm t)
    (hn : s.Nodup) (f : Bits → Int) (x : Bits) : alt s f x = alt t f x := by
  induction h generalizing x with
  | nil => rfl
  | cons a hp ih =>
    simp only [alt,ih (List.nodup_cons.mp hn).2]
  | swap i j zs =>
    have hji : j ≠ i := by
      intro eq
      exact (List.nodup_cons.mp hn).1 (by simp [eq])
    simp only [alt,commute x j i hji]
    omega
  | trans h₁ h₂ ih₁ ih₂ =>
    exact (ih₁ hn x).trans (ih₂ (h₁.nodup_iff.mp hn) x)

inductive Tree (α : Type) where
| halt (answer : α)
| ask (i : Nat) (zero one : Tree α)

variable {α : Type}
def run : Tree α → Bits → α
| .halt a,_ => a
| .ask i l r,x => if x i then run r x else run l x

def depth : Tree α → Nat
| .halt _ => 0
| .ask _ l r => max (depth l) (depth r) + 1

theorem outside (t : List Nat) (i : Nat) (h : i ∉ t)
    (f g : Bits → Int) (x : Bits) :
    alt t (fun y => if y i then g y else f y) x =
      if x i then alt t g x else alt t f x := by
  induction t generalizing x with
  | nil => rfl
  | cons j t ih =>
    have hij : j ≠ i := by intro e; exact h (by simp [e])
    have ht : i ∉ t := fun a => h (by simp [a])
    simp only [alt,ih ht,show ∀ b, put x j b i = x i from
      fun b => by simp [put,hij]]
    split <;> rfl

theorem constant_zero (t : List Nat) (c : Int) (x y : Bits) :
    alt t (fun _ => c) x = alt t (fun _ => c) y := by
  induction t generalizing x y with
  | nil => rfl
  | cons i t ih => rw [alt,alt,ih (put x i false) (put y i false),ih (put x i true) (put y i true)]

theorem cancel (p : Tree α) (t : List Nat) (h : t.Nodup)
    (small : depth p < t.length) (f : α → Int) (x : Bits) :
    alt t (fun y => f (run p y)) x = 0 := by
  induction p generalizing t x with
  | halt a =>
    cases t with
    | nil => simp at small
    | cons i t =>
      simp only [alt,run]
      exact Int.sub_eq_zero.mpr (constant_zero _ _ _ _)
  | ask i l r il ir =>
    simp only [depth] at small
    have eq : (fun y => f (run (.ask i l r) y)) =
        (fun y => if y i then f (run r y) else f (run l y)) := by
      funext y; simp only [run]; split <;> rfl
    rw [eq]
    by_cases hi : i ∈ t
    · have hp := List.perm_cons_erase hi
      have hn := List.nodup_cons.mp (hp.nodup_iff.mp h)
      have len := List.length_erase_of_mem hi
      rw [reorder hp h,alt,outside _ _ hn.1,outside _ _ hn.1]
      simp only [show put x i false i = false by simp [put],
                 show put x i true i = true by simp [put],Bool.false_eq_true,
                 ite_false,ite_true]
      rw [il _ hn.2 (by omega),ir _ hn.2 (by omega),Int.sub_self]
    · rw [outside _ _ hi,ir _ h (by omega),il _ h (by omega)]
      simp

theorem same_histogram (p : Tree α) (t : List Nat) (h : t.Nodup)
    (small : depth p < t.length) (event : α → Bool) (x : Bits) :
    count t (fun y => event (run p y)) false x =
    count t (fun y => event (run p y)) true x := by
  have hz := cancel p t h small (fun a => if event a then 1 else 0) x
  have eq := histogram t (fun y => event (run p y)) x
  unfold ind at eq
  rw [hz] at eq
  omega

def readAll : List Nat → Bool → Tree Bool
| [],b => .halt b
| i::t,b => .ask i (readAll t b) (readAll t (!b))

def xorBits : List Nat → Bits → Bool → Bool
| [],_,b => b
| i::t,x,b => xorBits t x (if x i then !b else b)

theorem full_cost (t : List Nat) (b : Bool) : depth (readAll t b) = t.length := by
  induction t generalizing b with
  | nil => rfl
  | cons i t ih => rw [readAll,depth,ih,ih,Nat.max_self,List.length_cons]

theorem decode (t : List Nat) (b : Bool) (x : Bits) :
    run (readAll t b) x = xorBits t x b := by
  induction t generalizing b with
  | nil => rfl
  | cons i t ih => simp only [readAll,run,xorBits,ih]; split <;> rfl

end Rotor.Parity
