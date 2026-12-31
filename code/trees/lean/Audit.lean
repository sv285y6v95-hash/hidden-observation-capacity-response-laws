import Lean.Elab.Command
import Lean.Util.CollectAxioms
import TreeLaw
import GridCheck
import LawsCheck
import PrecisionCheck
import Probecheck
import RiskCheck
import SquareCheck
import Survey
import Types

/- The explicit reports below are a reading guide. Check *every* declaration
   in the imported project modules, including those absent from the guide. -/
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let auxiliaries : List Name := [`GridCheck, `LawsCheck, `PrecisionCheck, `Probecheck, `RiskCheck, `SquareCheck, `Survey, `Types]
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`TreeLaw).isPrefixOf mod || auxiliaries.contains mod do continue
    modules := modules + 1
    for info in data.constants do
      match info with
      | .axiomInfo _ => throwError "Unexpected axiom {info.name} in {mod}"
      | .thmInfo _ => theorems := theorems + 1
      | _ => pure ()
      for ax in ← collectAxioms info.name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{info.name} in {mod} depends on forbidden axiom {ax}"
      declarations := declarations + 1
  if theorems == 0 then throwError "No TreeLaw theorems audited"
  logInfo m!"TreeLaw audit passed ({modules} modules, {declarations} declarations, {theorems} theorem declarations)"

#print axioms TreeLaw.Trials.identify
#print axioms TreeLaw.Trials.split
#print axioms TreeLaw.Trials.valid_run
#print axioms TreeLaw.Trials.degree_seen
#print axioms TreeLaw.Trials.choose_code
#print axioms TreeLaw.Trials.raw_forest
#print axioms TreeLaw.Trials.child_irreducible
#print axioms TreeLaw.Trials.recover_child
#print axioms TreeLaw.Trials.same_product
#print axioms TreeLaw.Code.eis
#print axioms TreeLaw.Code.same_forest
#print axioms TreeLaw.reconstruct
#print axioms TreeLaw.Weighted.identify
#print axioms TreeLaw.Weighted.irr
#print axioms TreeLaw.Weighted.recover
#print axioms TreeLaw.Weighted.compare
#print axioms TreeLaw.Boundary.first
#print axioms TreeLaw.Boundary.cross
#print axioms TreeLaw.Boundary.liftGap
#print axioms TreeLaw.Boundary.Gap.lower
#print axioms TreeLaw.Boundary.Gap.exact
#print axioms TreeLaw.Boundary.Gap.separates
#print axioms TreeLaw.Boundary.interval
#print axioms TreeLaw.Boundary.hierarchy
#print axioms TreeLaw.Trials.Counts.joining
#print axioms TreeLaw.Trials.tally_sum
#print axioms TreeLaw.Trials.histogram
#print axioms TreeLaw.Trials.matching_inverse
#print axioms TreeLaw.Probes.path_eval
#print axioms TreeLaw.Probes.path_peak
#print axioms TreeLaw.Probes.star_peak
#print axioms TreeLaw.Probes.triangular
#print axioms TreeLaw.Nested.square
#print axioms TreeLaw.Nested.Channel.criterion
#print axioms TreeLaw.Nested.Channel.through
#print axioms TreeLaw.Nested.Channel.column
#print axioms TreeLaw.Nested.Channel.unique_name
#print axioms TreeLaw.Nested.injective_trunk
#print axioms TreeLaw.Nested.matching_extension
#print axioms TreeLaw.Nested.independent_extension
#print axioms TreeLaw.Nested.read_edge
#print axioms TreeLaw.Nested.edge_or_fork
#print axioms TreeLaw.Exposure.ramp_change
#print axioms TreeLaw.Exposure.stability
#print axioms TreeLaw.Exposure.Local.local_stability
#print axioms TreeLaw.Orientation.odd_square
#print axioms TreeLaw.Orientation.min_recovery
#print axioms TreeLaw.Orientation.variation_sum
#print axioms TreeLaw.Exposure.Local.charge_id
#print axioms TreeLaw.Exposure.Local.two_sided
#print axioms TreeLaw.Distance.square_tv
#print axioms TreeLaw.Distance.tensor_bound
#print axioms TreeLaw.Distance.discard
#print axioms TreeLaw.Distance.poisson_sum
#print axioms TreeLaw.Distance.poisson_affinity
#print axioms TreeLaw.Nested.Channel.principal
#print axioms TreeLaw.Nested.Channel.exposed_of_accessible
#print axioms TreeLaw.Nested.Channel.extend
#print axioms TreeLaw.Nested.Channel.cover_iff
#print axioms TreeLaw.Nested.Channel.upper_mass
#print axioms TreeLaw.Nested.Channel.retention
#print axioms TreeLaw.Nested.Channel.recover
#print axioms SquareCheck.same_nested_law
#print axioms TreeLaw.Void.success_iff
#print axioms TreeLaw.Void.bonferroni
#print axioms TreeLaw.Void.binomial_to_void
#print axioms TreeLaw.Void.factorial_to_void
#print axioms TreeLaw.Exposure.Law.raw_eq
#print axioms TreeLaw.Exposure.raw_stability
#print axioms TreeLaw.Exposure.Local.raw_stability
#print axioms TreeLaw.Exposure.scale_bound
#print axioms PrecisionCheck.fixed_flip
#print axioms PrecisionCheck.diagonal
#print axioms PrecisionCheck.diagonal_exceeds
