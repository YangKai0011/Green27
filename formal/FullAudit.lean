import Merged
import ProofAlignment
import Lean.Util.CollectAxioms
open Lean Elab Command Meta Green27.Repair Green27.Repair.Robust
#print Merged.Theorem12
#print Merged.Profile
#print Merged.R
#print Merged.count
#print Endpoint.Partition
#print Boundary.SharpAtOne
#print Boundary.Beyond
#print Boundary.minimum
#print Boundary.ratios
#print Boundary.logRatio
#print Boundary.Maximum
#print Boundary.Partners
#print Boundary.Dense
#print Divergence.ArbitraryFactor
#print Divergence.Breaks
#print Divergence.Stage
#print axioms Merged.headlines
#check Green27.Closure.elementary
#check Green27.Closure.explicit_upper
#check Green27.Closure.upper_closed
#check Green27.Repair.Boundary.beyond
#check Green27.Repair.Boundary.min_attained
#check Green27.Repair.Boundary.sharp_at_one
#check Green27.Repair.Boundary.theorem13
#check Green27.Repair.Critical.all_lengths
#check Green27.Repair.Critical.compress
#check Green27.Repair.Critical.cover
#check Green27.Repair.Critical.decode_mean
#check Green27.Repair.Critical.endpoint
#check Green27.Repair.Critical.enough
#check Green27.Repair.Critical.entry_crit
#check Green27.Repair.Critical.exponential
#check Green27.Repair.Critical.frame_flat
#check Green27.Repair.Critical.halve
#check Green27.Repair.Critical.net_coarse
#check Green27.Repair.Critical.overlap
#check Green27.Repair.Critical.painted
#check Green27.Repair.Critical.pair_density
#check Green27.Repair.Critical.path_cap
#check Green27.Repair.Critical.room_for
#check Green27.Repair.Critical.sparse
#check Green27.Repair.Critical.steps
#check Green27.Repair.Critical.taylor
#check Green27.Repair.CriticalSharp.endpoint_lower
#check Green27.Repair.CriticalSharp.obstruction_proof
#check Green27.Repair.CriticalSharp.signed_lower
#check Green27.Repair.Details.pruning_path
#check Green27.Repair.Details.real_cutoff
#check Green27.Repair.Divergence.arbitrary_factor
#check Green27.Repair.Divergence.eventual_lower
#check Green27.Repair.Duality.prime_rectification
#check Green27.Repair.Duality.signed_sumsets
#check Green27.Repair.Endpoint.balanced_prime
#check Green27.Repair.Endpoint.critical_partition
#check Green27.Repair.Endpoint.difference_tail
#check Green27.Repair.Endpoint.dissociated_limit
#check Green27.Repair.Endpoint.joint
#check Green27.Repair.Endpoint.joint_transfer
#check Green27.Repair.Endpoint.partition_of_net
#check Green27.Repair.Endpoint.polynomial_order
#check Green27.Repair.Endpoint.rate
#check Green27.Repair.Endpoint.sharp_rank
#check Green27.Repair.Extensions.density
#check Green27.Repair.Extensions.fails
#check Green27.Repair.Extensions.lifted_lower
#check Green27.Repair.Extensions.lifted_upper
#check Green27.Repair.Geometry.fine_cover
#check Green27.Repair.Layers.log_obstruction
#check Green27.Repair.Layers.prime_deficit
#check Green27.Repair.Layers.prime_layers
#check Green27.Repair.Layers.projection_bounds
#check Green27.Repair.Layers.within
#check Green27.Repair.Merged.assemble
#check Green27.Repair.Merged.attained
#check Green27.Repair.Merged.correct
#check Green27.Repair.Merged.maximum_iff
#check Green27.Repair.Merged.theorem12
#check Green27.Repair.Rectangle.Alignment.completion_variants
#check Green27.Repair.Rectangle.Alignment.crossing
#check Green27.Repair.Rectangle.Alignment.envelope
#check Green27.Repair.Rectangle.Alignment.small_high
#check Green27.Repair.Rectangle.Blocks.absorption
#check Green27.Repair.Rectangle.Blocks.contraction
#check Green27.Repair.Rectangle.Blocks.row_choice
#check Green27.Repair.Rectangle.Completion.at_scale
#check Green27.Repair.Rectangle.Completion.completion
#check Green27.Repair.Rectangle.Exact.data
#check Green27.Repair.Rectangle.Exact.lower
#check Green27.Repair.Rectangle.Exact.output_two
#check Green27.Repair.Rectangle.Exact.prime_field
#check Green27.Repair.Rectangle.Exact.reduction
#check Green27.Repair.Rectangle.Exact.testing
#check Green27.Repair.Rectangle.Paper.cover
#check Green27.Repair.Rectangle.Paper.incident
#check Green27.Repair.Rectangle.Pieces.cut
#check Green27.Repair.Rectangle.Pieces.eight
#check Green27.Repair.Rectangle.Rows.missing_count
#check Green27.Repair.Rectangle.Rows.records_count
#check Green27.Repair.Rectangle.Rows.signs_valid
#check Green27.Repair.Rectangle.Rows.triple
#check Green27.Repair.Rectangle.Sampling.two_sided
#check Green27.Repair.Rectangle.at_table
#check Green27.Repair.Rectangle.criterion
#check Green27.Repair.Rectangle.short_lists
#check Green27.Repair.Rectangle.simultaneous
#check Green27.Repair.ReductionMod.reduce_layers
#check Green27.Repair.Robust.Coding.integer_lifts
#check Green27.Repair.Robust.D_spread
#check Green27.Repair.Robust.approx_maps
#check Green27.Repair.Robust.power_maps
#check Green27.Repair.Robust.power_packing
#check Green27.Repair.Robust.robust_packing
#check Green27.Repair.Selected.Table.On.bounded_of_freq
#check Green27.Repair.Selected.balanced_bound
#check Green27.Repair.Selected.freiman_count
#check Green27.Repair.Selected.growing_order
#check Green27.Repair.Selected.joint
#check Green27.Repair.Selected.least_prime
#check Green27.Repair.Selected.prune
#check Green27.Repair.Selected.rectify
#check Green27.Repair.Selected.repeated_growth
#check Green27.Repair.Selected.successors
#check Green27.Repair.System.all_roots
#check Green27.Repair.System.edge_bound
#check Green27.Repair.System.good_mass
#check Green27.Repair.System.weighted_bound
#check Green27.Repair.System.weighted_overlap
#check Green27.Repair.Universal.fine_theorem
#check Green27.Repair.Universal.rank_eq
#check Green27.Repair.Universal.torsion_order
#check Green27.Repair.mass_proof
#check Green27.Repair.repair_tree
#check Green27.Repair.root_estimate
#check Green27.Sparse.Chart.crossing_classes
#check Green27.Sparse.Chart.sharp_high_phase_bound
#check Green27.Sparse.Graph.high_cover
#check Green27.Sparse.Regime.State.finish
#check Green27.Sparse.Tab.Strict.residual
#check Green27.Sparse.alphabet_large
#check Green27.Sparse.extension41
#check Green27.Sparse.extension_large
#check Green27.Sparse.proposition31
#check Green27.all_odd_prime_binary_construction
set_option maxHeartbeats 200000000 in
run_cmd do
  liftTermElabM do
    let env ← getEnv
    let allowed := #[`propext, `Classical.choice, `Quot.sound]
    let mut members : NameSet := {}
    let mut proofs : Nat := 0
    let mut total : Nat := 0
    let mut modules : Nat := 0
    for i in [:env.header.moduleNames.size] do
      let mod := env.header.moduleNames[i]!
      unless #[`Green27RepairAudit,`Green27NewChapters,`Green27Critical,`Green27CriticalSharp,`Green27Remaining,`Green27Rectangle,`ProofAlignment,`Arbitrary,`CriticalPartition,`CriticalJoint,`CriticalConsequences,`Boundary,`Lifted,`ReductionMod,`Details,`Merged].contains mod do continue
      modules := modules+1
      let mut num : Nat := 0
      for nm in env.header.moduleData[i]!.constNames do
        let some ci := env.find? nm | throwError "missing declaration {nm}"
        members := members.insert nm
        total := total+1
        if let .axiomInfo _ := ci then throwError "local axiom {nm}"
        if ci.isUnsafe then throwError "unsafe declaration {nm}"
        unless ← isProp ci.type do continue
        proofs := proofs+1
        num := num+1
        for ax in ← Lean.collectAxioms nm do
          unless allowed.contains ax do throwError "unexpected axiom {ax} in {nm}"
      logInfo m!"COUNT {mod} proof declarations {num}"
    unless modules == 16 do throwError "wrong project module set"
    logInfo m!"COUNT all {total} proofs {proofs}"
    let items : Array (String × Array Name) := #[
      ("1.1",#[``Green27.Repair.Rectangle.Exact.prime_field,``Green27.Repair.Rectangle.Exact.lower,``Green27.Closure.explicit_upper,``Green27.Closure.elementary]),
      ("1.2",#[``Green27.Repair.Selected.repeated_growth,``Green27.Repair.Selected.joint,``Green27.Repair.Merged.theorem12,``Green27.Repair.Merged.maximum_iff,``Green27.Repair.Merged.correct,``Green27.Repair.Critical.all_lengths,``Green27.Repair.Critical.endpoint,``Green27.Repair.Critical.pair_density,``Green27.Repair.Endpoint.joint]),
      ("1.3",#[``Green27.Repair.Boundary.theorem13,``Green27.Repair.Boundary.sharp_at_one,``Green27.Repair.Boundary.beyond,``Green27.Repair.Boundary.min_attained,``Green27.Repair.Merged.attained,``Green27.Repair.Divergence.arbitrary_factor,``Green27.Repair.Divergence.eventual_lower]),
      ("2.3",#[``Green27.Repair.Rectangle.short_lists]),
      ("2.4",#[``Green27.Repair.Rectangle.Blocks.absorption]),
      ("2.5",#[``Green27.Repair.Rectangle.Sampling.two_sided]),
      ("2.6",#[``Green27.Repair.Rectangle.Blocks.contraction,``Green27.Repair.Rectangle.Blocks.row_choice]),
      ("2.7",#[``Green27.Repair.Rectangle.Completion.completion,``Green27.Repair.Rectangle.Completion.at_scale,``Green27.Sparse.Regime.State.finish,``Green27.Repair.Rectangle.Alignment.completion_variants]),
      ("3.1",#[``Green27.Sparse.proposition31,``Green27.Sparse.alphabet_large]),
      ("3.2",#[``Green27.Repair.Rectangle.Pieces.eight,``Green27.Repair.Rectangle.Pieces.cut]),
      ("3.3",#[``Green27.Sparse.Chart.crossing_classes,``Green27.Sparse.Graph.high_cover,``Green27.Repair.Rectangle.Paper.cover,``Green27.Repair.Rectangle.Alignment.crossing]),
      ("3.4",#[``Green27.Sparse.Chart.sharp_high_phase_bound,``Green27.Repair.Rectangle.Paper.incident,``Green27.Repair.Rectangle.Alignment.small_high]),
      ("4.1",#[``Green27.Sparse.extension41,``Green27.Sparse.extension_large]),
      ("5.1",#[``Green27.Repair.Rectangle.Exact.reduction,``Green27.Repair.Rectangle.Exact.output_two,``Green27.Repair.Rectangle.Exact.data,``Green27.Sparse.Tab.Strict.residual]),
      ("6.2",#[``Green27.Repair.repair_tree,``Green27.Repair.System.all_roots]),
      ("6.3",#[``Green27.Repair.root_estimate,``Green27.Repair.System.good_mass,``Green27.Repair.mass_proof]),
      ("7.1",#[``Green27.Repair.System.weighted_overlap,``Green27.Repair.System.weighted_bound]),
      ("7.2",#[``Green27.Repair.Rectangle.Alignment.envelope,``Green27.Repair.System.edge_bound]),
      ("8.1",#[``Green27.Repair.Rectangle.criterion,``Green27.Repair.Rectangle.Rows.triple,``Green27.Repair.Rectangle.Rows.signs_valid,``Green27.Repair.Rectangle.Rows.records_count,``Green27.Repair.Rectangle.Rows.missing_count]),
      ("8.2",#[``Green27.Repair.Rectangle.at_table,``Green27.Repair.Rectangle.simultaneous,``Green27.Repair.Rectangle.Exact.testing]),
      ("9",#[``Green27.all_odd_prime_binary_construction,``Green27.Closure.upper_closed]),
      ("10.1",#[``Green27.Repair.Universal.fine_theorem,``Green27.Repair.Universal.rank_eq,``Green27.Repair.Universal.torsion_order,``Green27.Repair.Geometry.fine_cover]),
      ("10.2",#[``Green27.Repair.Duality.signed_sumsets,``Green27.Repair.Duality.prime_rectification]),
      ("10.3",#[``Green27.Repair.Robust.robust_packing,``Green27.Repair.Robust.power_packing,``Green27.Repair.Robust.D_spread]),
      ("11.1",#[``Green27.Repair.Details.pruning_path,``Green27.Repair.Selected.prune,``Green27.Repair.Selected.successors,``Green27.Repair.Selected.Table.On.bounded_of_freq,``Green27.Repair.Critical.frame_flat,``Green27.Repair.Endpoint.sharp_rank,``Green27.Repair.Endpoint.rate]),
      ("11.2",#[``Green27.Repair.Critical.enough,``Green27.Repair.Critical.sparse,``Green27.Repair.Critical.exponential,``Green27.Repair.Critical.painted]),
      ("11.3",#[``Green27.Repair.Critical.overlap,``Green27.Repair.Critical.path_cap]),
      ("11.4",#[``Green27.Repair.Critical.net_coarse,``Green27.Repair.Critical.decode_mean]),
      ("11.5",#[``Green27.Repair.Critical.halve,``Green27.Repair.Critical.taylor,``Green27.Repair.Critical.compress]),
      ("11.6",#[``Green27.Repair.Critical.cover,``Green27.Repair.Critical.steps,``Green27.Repair.Critical.room_for]),
      ("11.7",#[``Green27.Repair.Endpoint.critical_partition,``Green27.Repair.Endpoint.partition_of_net,``Green27.Repair.Endpoint.sharp_rank,``Green27.Repair.Endpoint.rate,``Green27.Repair.Critical.entry_crit,``Green27.Repair.Endpoint.joint_transfer]),
      ("12.1",#[``Green27.Repair.Details.real_cutoff,``Green27.Repair.Endpoint.difference_tail]),
      ("12.2",#[``Green27.Repair.Merged.theorem12,``Green27.Repair.Merged.assemble,``Green27.Repair.Endpoint.joint,``Green27.Repair.Selected.freiman_count,``Green27.Repair.Endpoint.dissociated_limit]),
      ("12.3",#[``Green27.Repair.Robust.approx_maps,``Green27.Repair.Robust.power_maps]),
      ("12.4",#[``Green27.Repair.Merged.assemble,``Green27.Repair.Selected.balanced_bound,``Green27.Repair.Selected.least_prime]),
      ("12.5",#[``Green27.Repair.Merged.theorem12,``Green27.Repair.Selected.rectify,``Green27.Repair.Endpoint.polynomial_order,``Green27.Repair.Selected.growing_order,``Green27.Repair.Endpoint.balanced_prime]),
      ("13.1",#[``Green27.Repair.Layers.prime_layers,``Green27.Repair.Layers.prime_deficit,``Green27.Repair.Layers.projection_bounds,``Green27.Repair.Layers.within]),
      ("13.2",#[``Green27.Repair.CriticalSharp.signed_lower,``Green27.Repair.CriticalSharp.obstruction_proof,``Green27.Repair.CriticalSharp.endpoint_lower,``Green27.Repair.Layers.log_obstruction]),
      ("13.mod",#[``Green27.Repair.ReductionMod.reduce_layers]),
      ("13.3",#[``Green27.Repair.Robust.Coding.integer_lifts,``Green27.Repair.Extensions.density,``Green27.Repair.Extensions.lifted_upper,``Green27.Repair.Extensions.lifted_lower,``Green27.Repair.Extensions.fails,``Green27.Repair.Divergence.arbitrary_factor])]
    for (item,names) in items do
      for nm in names do
        let some (.thmInfo _) := env.find? nm | throwError "not a theorem {nm}"
        unless members.contains nm do throwError "not in compiled mathematical modules {nm}"
        let axs ← Lean.collectAxioms nm
        for ax in axs do
          unless allowed.contains ax do throwError "unexpected axiom {ax} in {nm}"
        logInfo m!"ITEM {item} {nm} OK"
    for (nm,goal) in #[
        (``Rectangle.Exact.prime_field,``Green27.Closure.Theorem11),
        (``Critical.all_lengths,``Critical.AllLengths),
        (``Critical.endpoint,``Critical.Target), (``Endpoint.joint,``Endpoint.Joint),
        (``Merged.theorem12,``Merged.Theorem12), (``Divergence.arbitrary_factor,``Divergence.ArbitraryFactor),
        (``Boundary.sharp_at_one,``Boundary.SharpAtOne),(``Boundary.beyond,``Boundary.Beyond),
        (``Selected.repeated_growth,``Additive.GrowthTarget),
        (``Green27.Sparse.proposition31,``Green27.Sparse.Proposition31),
        (``Green27.Sparse.extension41,``Green27.Sparse.Extension41),
        (``Rectangle.Exact.reduction,``Rectangle.Exact.Reduction),
        (``repair_tree,``RepairTreeTarget),
        (``Rectangle.criterion,``Rectangle.Criterion),
        (``Rectangle.simultaneous,``Rectangle.Approximation),
        (``Rectangle.at_table,``Rectangle.AtTable),
        (``robust_packing,``Target),(``approx_maps,``MapTarget),
        (``Selected.joint,``Selected.JointTarget),(``Coding.integer_lifts,``Coding.IntegerTarget)] do
      let some (.thmInfo ci) := env.find? nm | throwError "not a theorem {nm}"
      unless ← withTransparency .all (isDefEq ci.type (mkConst goal)) do
        throwError "target mismatch {goal} {nm}"
      logInfo m!"TARGET {goal} VERIFIED {nm}"
    for (start,required) in #[
        (``Merged.headlines,#[``Rectangle.Exact.prime_field,``repair_tree,``Merged.theorem12,``Boundary.theorem13]),
        (``Merged.theorem12,#[``Endpoint.joint,``Endpoint.critical_partition,``Endpoint.sharp_rank,``Critical.cover,
          ``Critical.halve,``Critical.taylor,``Critical.net_coarse,``Critical.enough,``Critical.overlap,
          ``Selected.freiman_count,``Selected.balanced_bound,``Endpoint.dissociated_limit]),
        (``Details.real_cutoff,#[``Endpoint.difference_tail,``Critical.transfer]),
        (``Boundary.theorem13,#[``Boundary.minimum,``Boundary.min_attained,``CriticalSharp.signed_lower,
          ``Critical.all_lengths,``Divergence.eventual_lower,``Divergence.arbitrary_factor,``Divergence.stage]),
        (``Extensions.fails,#[``Divergence.arbitrary_factor,``Coding.integer_lifts]),
        (``Rectangle.Exact.prime_field,#[``Rectangle.Exact.large,``Rectangle.Exact.testing,
          ``Rectangle.Exact.data,``Green27.Sparse.Tab.Strict.residual,``Rectangle.criterion,
          ``Green27.Resolution.triple_bound,``Rectangle.table_packing,``repair_tree,
          ``Green27.Sparse.Tab.Strict.Residual.close,``Green27.Sparse.extension_large,
          ``Green27.Sparse.alphabet_large,``Green27.Closure.upper_closed]),
        (``Rectangle.Exact.reduction,#[``Green27.Sparse.Tab.Strict.maximal_stage,
          ``Green27.Sparse.Tab.Strict.prepare,``Rectangle.Exact.output_two,
          ``Rectangle.Exact.blocks,``Rectangle.Exact.data]),
        (``Rectangle.criterion,#[``Rectangle.Rows.columns,``Rectangle.Rows.degrees,
          ``Rectangle.Rows.edges,``Rectangle.Rows.triple,``Rectangle.Data.threshold]),
        (``Rectangle.at_table,#[``Rectangle.simultaneous,``Rectangle.table_packing,
          ``Rectangle.Rows.recover,``Rectangle.boxes,``repair_tree]),
        (``Selected.repeated_growth,#[``repair_tree,``Geometry.fine_cover,
          ``Duality.signed_sumsets,``Selected.transfer]),
        (``approx_maps,#[``robust_packing,``error_transfer]),
        (``large_examples,#[``Coding.integer_lifts,``Coding.finite_words])] do
      let mut queue := [start]
      let mut seen : NameSet := {}
      let mut visited : Nat := 0
      for _ in [:total+1] do
        let nm::rest := queue | break
        queue := rest
        visited := visited+1
        let some ci := env.find? nm | throwError "missing {nm}"
        let mut deps := ci.type.getUsedConstants
        if let some value := ci.value? (allowOpaque := true) then
          deps := deps ++ value.getUsedConstants
        for n in deps do
          unless members.contains n do continue
          if seen.contains n then continue
          seen := seen.insert n
          queue := n::queue
      unless queue.isEmpty do throwError "unfinished traversal"
      for n in required do
        unless seen.contains n do throwError "missing dependency {n} of {start}"
      for n in #[``Green27.Sparse.green27,``Green27.Sparse.fixedLower,``Green27.Sparse.largeSet,
          ``Green27.Sparse.Tab.Residual.contradiction,``Green27.Sparse.Tab.Residual.all_codes,
          ``Green27.Checked.minimum] do
        if seen.contains n then throwError "unexpected dependence on the prior endpoint {n}"
      if start == ``Merged.theorem12 || start == ``Details.real_cutoff then
        for forbidden in #[``Selected.transfer,``Selected.joint,``Selected.repeated_growth,``Selected.joint_transfer] do
          if seen.contains forbidden then throwError "power-saving fallback {forbidden}"
        logInfo m!"CRITICAL ONLY {start}"
      logInfo m!"TRACE {start} reachable {visited} includes {required}"
    logInfo "MERGED REVIEW PASSED"
