module

public import TreeLaw.Generic.Rank
public import TreeLaw.Generic.Response

/-!
Weighted rooted-tree inverse. Support determines the unique minimum
realization as an activity-labelled rooted tree. At minimum size the
atom masses determine the retention labels too. Competitors of larger
order need not be identifiable.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace TreeLaw.Generic

namespace Forest
variable {F G : Forest} {paid : Prop}

theorem regular_iff (F : Forest) : F.Regular ↔ AlgebraicIndependent ℚ F.acts.get := by
  have e : F.params = Set.range F.acts.get := by
    ext x
    exact List.mem_iff_get
  rw [Regular,e,List.nodup_iff_injective_get]
  exact ⟨fun h => .of_subtype_range h.1 h.2,fun h => ⟨h.injective,h.to_subtype_range⟩⟩

theorem Same.activities (h : Same paid F G) : F.acts.Perm G.acts := by
  induction h with
  | nil => exact .refl _
  | join e _ _ _ ih jh => exact (List.Perm.cons _ (ih.append jh)).trans e.perm.symm

end Forest

structure Root where
  scale : ℝ
  branches : Forest

namespace Root
variable {m : Model} {U V : Root}

def sound (T : Root) (m : Model) :=
  0 < T.scale ∧ (m = .matching → T.scale = 1) ∧ T.branches.sound

def generic (T : Root) := AlgebraicIndependent ℚ T.branches.acts.get

def order (T : Root) := 1 + T.branches.acts.length

def law (T : Root) (m : Model) (z : ℝ) := T.branches.observed m T.scale z

def support (T : Root) (m : Model) : Set ℝ := {z | 0 < T.law m z}

def Equivalent (paid : Prop) (U V : Root) :=
  U.scale = V.scale ∧ Forest.Same paid U.branches V.branches

theorem support_eq (hu : U.sound m) :
    U.support m = (↑(U.branches.support m U.scale) : Set ℝ) := by
  ext x
  simp only [support,Set.mem_ofPred_eq,law,Forest.sampled_law hu.2.2 hu.2.1,
    mem_coe,Forest.mem_support hu.2.2]

theorem align (hu : U.sound m) (hv : V.sound m) (eq : U.support m = V.support m) :
    U.scale = V.scale ∧ U.branches.vals m = V.branches.vals m := by
  rw [support_eq hu,support_eq hv] at eq
  exact Forest.read_scale hu.2.2 hv.2.2 hu.1 hv.1 hu.2.1 hv.2.1 (coe_injective eq)

/-- No independence condition is imposed on the competitor. -/
theorem minimal_support (hu : U.sound m) (hv : V.sound m) (gu : U.generic)
    (eq : U.support m = V.support m) :
    U.order ≤ V.order ∧
      (V.order ≤ U.order → V.generic ∧ Equivalent False U V) := by
  obtain ⟨scale,vals⟩ := align hu hv eq
  have gf := U.branches.regular_iff.mpr gu
  obtain ⟨le,rigid⟩ := Forest.smallest hu.2.2 gf vals
  refine ⟨Nat.add_le_add_left le 1,fun e => ?_⟩
  have gg := rigid (Nat.le_of_add_le_add_left e)
  exact ⟨V.branches.regular_iff.mp gg,scale,Forest.identify_regular hu.2.2 gf hv.2.2 gg vals
    (fun impossible => impossible.elim)⟩

theorem minimal_law (hu : U.sound m) (hv : V.sound m) (gu : U.generic)
    (eq : U.law m = V.law m) :
    U.order ≤ V.order ∧
      (V.order ≤ U.order → V.generic ∧ Equivalent True U V) := by
  have supp : U.support m = V.support m := by rw [support,support,eq]
  obtain ⟨scale,vals⟩ := align hu hv supp
  obtain ⟨le,rigid⟩ := minimal_support hu hv gu supp
  refine ⟨le,fun e => ?_⟩
  have gg := (rigid e).1
  have atoms (x) : U.branches.atoms m U.scale x = V.branches.atoms m U.scale x := by
    have a := congrFun eq x
    unfold law at a
    rw [Forest.sampled_law hu.2.2 hu.2.1,Forest.sampled_law hv.2.2 hv.2.1,← scale] at a
    exact a
  exact ⟨gg,scale,Forest.identify_regular hu.2.2 (U.branches.regular_iff.mpr gu)
    hv.2.2 (V.branches.regular_iff.mpr gg) vals (fun _ => Forest.raw_ext hu.1 vals atoms)⟩

/-- Within the generic class the order does not have to be specified. -/
theorem weighted_inverse (hu : U.sound m) (hv : V.sound m) (gu : U.generic) (gv : V.generic)
    (eq : U.law m = V.law m) : Equivalent True U V :=
  ((minimal_law hu hv gu eq).2 (minimal_law hv hu gv eq.symm).1).2

theorem generic_support (hu : U.sound m) (hv : V.sound m) (gu : U.generic) (gv : V.generic)
    (eq : U.support m = V.support m) : Equivalent False U V :=
  ((minimal_support hu hv gu eq).2 (minimal_support hv hu gv eq.symm).1).2

end Root
end TreeLaw.Generic
