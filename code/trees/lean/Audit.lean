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
#print axioms TreeLaw.Nested.Channel.report_eq_of_atoms
#print axioms TreeLaw.Nested.Channel.observable_criterion
#print axioms TreeLaw.Nested.toss.inclusion
#print axioms TreeLaw.Nested.toss.total
#print axioms TreeLaw.Nested.toss.positive
#print axioms TreeLaw.Nested.Antimatroid.square_law
#print axioms TreeLaw.Nested.Channel.names_eq
#print axioms TreeLaw.Nested.Channel.row_eq
#print axioms TreeLaw.Nested.Channel.priced_iff
#print axioms TreeLaw.Nested.Antimatroid.support_order
#print axioms TreeLaw.Nested.Antimatroid.support_cover
#print axioms TreeLaw.Nested.Antimatroid.reconstruct
#print axioms TreeLaw.Nested.Antimatroid.decoder
#print axioms TreeLaw.Nested.Antimatroid.identify
#print axioms TreeLaw.Nested.Channel.information
#print axioms TreeLaw.Nested.Channel.ambiguous
#print axioms TreeLaw.Nested.Antimatroid.marginal_iff
#print axioms TreeLaw.Nested.Channel.pair_product
#print axioms TreeLaw.Nested.Channel.square_iff_rates
#print axioms TreeLaw.Nested.SquareBoundary.unequal_draws
#print axioms TreeLaw.Nested.SquareBoundary.dependent_coordinates
#print axioms TreeLaw.Nested.SquareBoundary.invisible_ground
#print axioms TreeLaw.Generic.Forest.sample_avg
#print axioms TreeLaw.Generic.Forest.partition_read
#print axioms TreeLaw.Generic.Forest.sampled_law
#print axioms TreeLaw.Generic.Forest.mem_support
#print axioms TreeLaw.Generic.Spec.unique
#print axioms TreeLaw.Generic.Forest.recover_rest
#print axioms TreeLaw.Generic.Forest.recover_group
#print axioms TreeLaw.Generic.Forest.recover_prices
#print axioms TreeLaw.Generic.Forest.identify_regular
#print axioms TreeLaw.Generic.Forest.generated_field
#print axioms TreeLaw.Generic.Forest.smallest
#print axioms TreeLaw.Generic.Root.minimal_support
#print axioms TreeLaw.Generic.Root.minimal_law
#print axioms TreeLaw.Generic.Root.weighted_inverse
#print axioms TreeLaw.Generic.Collision.larger_competitor
#print axioms TreeLaw.Orientation.odd_square_identity
#print axioms TreeLaw.Capacity.alphabet
#print axioms TreeLaw.Capacity.winner_exists
#print axioms TreeLaw.Capacity.Agree.local_encoder
#print axioms TreeLaw.Capacity.Setting.direct
#print axioms TreeLaw.Capacity.Setting.no_false
#print axioms TreeLaw.Capacity.Setting.theta_le
#print axioms TreeLaw.Cube.force_all
#print axioms TreeLaw.Cube.mgf
#print axioms TreeLaw.Capacity.Setting.overlap_row
#print axioms TreeLaw.Capacity.Setting.union_mean
#print axioms TreeLaw.Capacity.Setting.conditional_lower
#print axioms TreeLaw.Capacity.Setting.conditional_upper
#print axioms TreeLaw.Capacity.Setting.exact_success
#print axioms TreeLaw.Capacity.Setting.all_probability
#print axioms TreeLaw.Capacity.Setting.moments
#print axioms TreeLaw.Capacity.Setting.theta_lower
#print axioms TreeLaw.Capacity.Window.moment_limit
#print axioms TreeLaw.Capacity.Window.direct_window
#print axioms TreeLaw.Capacity.Channel.common
#print axioms TreeLaw.Capacity.Channel.output_variation
#print axioms TreeLaw.Capacity.Channel.joint_variation
#print axioms TreeLaw.Capacity.Channel.stability
#print axioms TreeLaw.Capacity.Diagonal.violates
#print axioms TreeLaw.Capacity.Diagonal.counterexample
#print axioms TreeLaw.Capacity.Orientation.integrate
#print axioms TreeLaw.Capacity.Orientation.compare
#print axioms TreeLaw.Capacity.Orientation.round
#print axioms TreeLaw.Capacity.Setting.bad_le
#print axioms TreeLaw.Capacity.Setting.sens_sq
#print axioms TreeLaw.Capacity.weighted_peak_bound
#print axioms TreeLaw.Capacity.unweighted_peak_bound
#print axioms TreeLaw.Capacity.constant_test_bound
#print axioms TreeLaw.Capacity.unit_test_bound
