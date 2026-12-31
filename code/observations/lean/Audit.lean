import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Rotor

/- The explicit reports below are a reading guide. Check *every* declaration
   in the imported project modules, including those absent from the guide. -/
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Rotor).isPrefixOf mod do continue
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
  if theorems == 0 then throwError "No Rotor theorems audited"
  logInfo m!"Rotor audit passed ({modules} modules, {declarations} declarations, {theorems} theorem declarations)"

#print axioms Rotor.Transfer.composition
#print axioms Rotor.Transfer.square_moment
#print axioms Rotor.Transfer.commuting_counterexample
#print axioms Rotor.Transport.common_bijection
#print axioms Rotor.Transport.separate
#print axioms Rotor.Transport.independent_swaps
#print axioms Rotor.Transport.partitions
#print axioms Rotor.Schedule.exact_cone
#print axioms Rotor.Schedule.simultaneous
#print axioms Rotor.Schedule.matching_all_schedules
#print axioms Rotor.Schedule.minimal_plan
#print axioms Rotor.Schedule.saving
#print axioms Rotor.Matching.weighted_nonvanishing
#print axioms Rotor.Tables.verify_entry
#print axioms Rotor.Tables.all_seven
#print axioms Rotor.Parity.same_histogram
#print axioms Rotor.Parity.parity_mass
#print axioms Rotor.Parity.full_cost
#print axioms Rotor.Parity.decode
#print axioms Rotor.Trials.no_reveal
#print axioms Rotor.Trials.tail
#print axioms Rotor.Walk.all_twelve
#print axioms Rotor.Walk.least_order
#print axioms Rotor.Walk.far
#print axioms Rotor.Direct.contracted
#print axioms Rotor.Direct.strict_every_host
#print axioms Rotor.Cyclic.full_histogram
#print axioms Rotor.Cyclic.half_energy
#print axioms Rotor.Characters.observable_distance
#print axioms Rotor.Trim.upper
#print axioms Rotor.Trim.attain
#print axioms Rotor.Trim.gap
#print axioms Rotor.Trim.from_all_masks
#print axioms Rotor.Trim.simulate
#print axioms Rotor.Trim.kernel_weights
#print axioms Rotor.Bridges.full_bridge
#print axioms Rotor.Bridges.induced_bridge
#print axioms Rotor.Bridges.cut_bridge
#print axioms Rotor.Bridges.bridges_match
#print axioms Rotor.Bridges.small_match
#print axioms Rotor.Bridges.small_ind
#print axioms Rotor.Bridges.small_det
#print axioms Rotor.Bridges.small_cover
#print axioms Rotor.Schedule.inventory_word
#print axioms Rotor.Schedule.gates_word
#print axioms Rotor.Schedule.legal_word
#print axioms Rotor.Schedule.nonzero_word
#print axioms Rotor.Schedule.full_window
#print axioms Rotor.Schedule.prefix_depth
#print axioms Rotor.Schedule.certificate
#print axioms Rotor.ParityTV.hidden_le_total
#print axioms Rotor.ParityTV.tvNumerator_formula
#print axioms Rotor.ParityTV.tvNumerator_plus_hidden
#print axioms Rotor.ParityTV.zero_query
#print axioms Rotor.ParityTV.full_query
#print axioms Rotor.ParityTV.hidden_mono_budget
#print axioms Rotor.ParityTV.revealed_anti_budget
#print axioms Rotor.ParityTV.batch_hidden_mono
#print axioms Rotor.ParityTV.tvNumerator_anti_budget
#print axioms Rotor.ParityTV.tvNumerator_zero_query
#print axioms Rotor.ParityTV.tvNumerator_full_query
