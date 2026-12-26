import Green27Rectangle
import Green27Remaining
import Lean.Util.CollectAxioms

namespace Green27.Repair.Rectangle.Review
open Finset Green27.Sparse Green27.Repair.System
open scoped Classical
noncomputable section

/-- The record count is spelled out as a sum over rows. This version
quantifies over every finite vertex set, every row set and every heavy
matching before constructing the continuation and the two leaves. -/
theorem lemma81 (K α a b c : ℝ) (kp : 1 ≤ K) (cp : 0 < c) (cu : c < 1/8)
    (ap : 0 ≤ α) (au : α < c/2) (lt : c/2 ≤ a) (gap : c/2 < b-2*α) :
    ∃ N : ℕ, ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E]
      (T : Rows V E), N ≤ Fintype.card V →
      (∀ i j, number (T.output i j) ≤ K) →
      (∀ i z, number (T.cross i z) ≤ K*nV V^(1/2+α)) →
      (∀ i z, number (T.light i z) ≤ K*nV V^(1/2-a)) →
      (∀ Y W : Finset V, (Y.card:ℝ) ≤ nV V^(1/2+c) → (W.card:ℝ) ≤ nV V^(1/2+c) →
        (↑(∑ e, (Y.filter (T.src e)).card*(W.filter (T.dst e)).card):ℝ) ≤ K*nV V^(3/2-b)) →
      ∃ g : System V E, T.Orients g ∧ g.Spreading (12*K) (c/2) α 3 ∧
        ∀ i z, g.power 3 i z ≤ nV V^(-1/2-c/2) := by
  let d : Data := ⟨K,α,a,b,c,kp,cp,cu,ap,au,lt,gap⟩
  obtain ⟨N,h⟩ := criterion d
  refine ⟨N,?_⟩
  intro V E _ _ _ T hn out cap rare test
  exact ⟨T.sys,h V E T hn ⟨out,cap,rare,fun Y W l r => by
    rw [T.records_count];exact test _ _ l r⟩⟩

theorem common_allowance {n x y h k : ℕ} {A B H J : ℝ}
    (s : 1 ≤ n) (v : (x:ℝ) ≤ A*(n:ℝ)^(1/2-alpha+beta))
    (w : (y:ℝ) ≤ B*(n:ℝ)^(1/2-xi))
    (f : (h:ℝ) ≤ Real.exp (H*(n:ℝ)^beta)) (g : (k:ℝ) ≤ (n:ℝ)^J) :
    let C := max (max A B) (max H J)
    FineBounds n x y h k C := by
  intro C
  have a : A ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have b : B ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have u : H ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have j : J ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨v.trans (mul_le_mul_of_nonneg_right a (by positivity)),
    w.trans (mul_le_mul_of_nonneg_right b (by positivity)),
    f.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right u (by positivity))),
    g.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast s) j)⟩

theorem full_minimum :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p : ℕ, p.Prime → 2 < p →
      let m : ℕ := sInf {n : ℕ | ∃ A : Finset (ZMod p),
        (2 ≤ A.card ∧ ∀ a ∈ A, ∀ b ∈ A, ∃ u ∈ A, ∃ v ∈ A,
          a+b=u+v ∧ ¬((a=u ∧ b=v) ∨ (a=v ∧ b=u))) ∧ A.card = n}
      c*(Real.log p)^2 ≤ (m:ℝ) ∧ (m:ℝ) ≤ C*(Real.log p)^2 :=
  Exact.prime_field

end
end Green27.Repair.Rectangle.Review
#print axioms Green27.Repair.Rectangle.Review.full_minimum
#print axioms Green27.Repair.Rectangle.Review.lemma81
#print axioms Green27.Repair.Rectangle.Review.common_allowance
#print Green27.Repair.Rectangle.Rows
#print Green27.Repair.Rectangle.Rows.Orients
#print Green27.Repair.Rectangle.Criterion
#print Green27.Repair.Rectangle.Rows.Simultaneous
#print Green27.Repair.Rectangle.AtTable
#print Green27.Repair.Rectangle.Exact.Reduction
#print Green27.Repair.Rectangle.Exact.TableBounds
#print Green27.Repair.Rectangle.Exact.Partition
#print Green27.Sparse.FineBounds
#print Green27.Repair.System.Spreading
#print Green27.Repair.RepairTreeTarget
#print Green27.Repair.Additive.GrowthTarget
#print Green27.Repair.Robust.Coding.IntegerTarget
#check Green27.all_odd_prime_binary_construction
#check Green27.Closure.upper_closed
#check Green27.Repair.Rectangle.Exact.prime_field
#check Green27.Repair.Rectangle.Exact.lower
#check Green27.Closure.explicit_upper
#check Green27.Closure.elementary
#check Green27.Repair.Selected.repeated_growth
#check Green27.Repair.Selected.joint
#check Green27.Repair.Rectangle.short_lists
#check Green27.Repair.Rectangle.Blocks.absorption
#check Green27.Repair.Rectangle.Sampling.two_sided
#check Green27.Repair.Rectangle.Blocks.contraction
#check Green27.Repair.Rectangle.Blocks.row_choice
#check Green27.Repair.Rectangle.Completion.completion
#check Green27.Repair.Rectangle.Completion.at_scale
#check Green27.Sparse.Regime.State.finish
#check Green27.Sparse.proposition31
#check Green27.Sparse.alphabet_large
#check Green27.Repair.Rectangle.Pieces.eight
#check Green27.Repair.Rectangle.Pieces.cut
#check Green27.Sparse.Chart.crossing_classes
#check Green27.Sparse.Graph.high_cover
#check Green27.Repair.Rectangle.Paper.cover
#check Green27.Sparse.Chart.sharp_high_phase_bound
#check Green27.Repair.Rectangle.Paper.incident
#check Green27.Sparse.extension41
#check Green27.Sparse.extension_large
#check Green27.Repair.Rectangle.Exact.reduction
#check Green27.Repair.Rectangle.Exact.output_two
#check Green27.Repair.Rectangle.Exact.data
#check Green27.Sparse.Tab.Strict.residual
#check Green27.Repair.repair_tree
#check Green27.Repair.System.all_roots
#check Green27.Repair.root_estimate
#check Green27.Repair.System.good_mass
#check Green27.Repair.mass_proof
#check Green27.Repair.System.weighted_overlap
#check Green27.Repair.System.weighted_bound
#check Green27.Repair.Rectangle.criterion
#check Green27.Repair.Rectangle.Rows.triple
#check Green27.Repair.Rectangle.Rows.signs_valid
#check Green27.Repair.Rectangle.Rows.records_count
#check Green27.Repair.Rectangle.Rows.missing_count
#check Green27.Repair.Rectangle.at_table
#check Green27.Repair.Rectangle.simultaneous
#check Green27.Repair.Rectangle.Exact.testing
#check Green27.Repair.Universal.fine_theorem
#check Green27.Repair.Universal.rank_eq
#check Green27.Repair.Universal.torsion_order
#check Green27.Repair.Geometry.fine_cover
#check Green27.Repair.Duality.signed_sumsets
#check Green27.Repair.Duality.prime_rectification
#check Green27.Repair.Robust.robust_packing
#check Green27.Repair.Robust.power_packing
#check Green27.Repair.Robust.D_spread
#check Green27.Repair.Selected.prune
#check Green27.Repair.Selected.successors
#check Green27.Repair.Selected.Frame.spread
#check Green27.Repair.Selected.Frame.rank
#check Green27.Repair.Selected.Table.On.bounded_of_freq
#check Green27.Repair.Selected.difference_tail
#check Green27.Repair.Selected.freiman_count
#check Green27.Repair.Selected.dissociated_bound
#check Green27.Repair.Robust.approx_maps
#check Green27.Repair.Robust.power_maps
#check Green27.Repair.Selected.balanced_bound
#check Green27.Repair.Selected.least_prime
#check Green27.Repair.Selected.rectify
#check Green27.Repair.Selected.growing_order
#check Green27.Repair.Selected.midpoint
#check Green27.Repair.Layers.prime_layers
#check Green27.Repair.Layers.prime_deficit
#check Green27.Repair.Layers.projection_bounds
#check Green27.Repair.Layers.within
#check Green27.Repair.Robust.obstruction_proof
#check Green27.Repair.Layers.log_obstruction
#check Green27.Repair.Robust.Coding.integer_lifts
#check Green27.Repair.Robust.large_examples
open Lean Elab Command Meta Green27.Repair Green27.Repair.Robust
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
      unless #[`Green27RepairAudit, `Green27NewChapters, `Green27Remaining,`Green27Rectangle].contains mod do continue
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
    unless modules == 4 do throwError "wrong project module set"
    logInfo m!"COUNT all {total} proofs {proofs}"
    let items : Array (String × Array Name) := #[
      ("9",#[``Green27.all_odd_prime_binary_construction,``Green27.Closure.upper_closed]),
      ("1.1",#[``Green27.Repair.Rectangle.Exact.prime_field,``Green27.Repair.Rectangle.Exact.lower,``Green27.Closure.explicit_upper,``Green27.Closure.elementary]),
      ("1.2",#[``Green27.Repair.Selected.repeated_growth,``Green27.Repair.Selected.joint]),
      ("2.3",#[``Green27.Repair.Rectangle.short_lists]),
      ("2.4",#[``Green27.Repair.Rectangle.Blocks.absorption]),
      ("2.5",#[``Green27.Repair.Rectangle.Sampling.two_sided]),
      ("2.6",#[``Green27.Repair.Rectangle.Blocks.contraction,``Green27.Repair.Rectangle.Blocks.row_choice]),
      ("2.7",#[``Green27.Repair.Rectangle.Completion.completion,``Green27.Repair.Rectangle.Completion.at_scale,``Green27.Sparse.Regime.State.finish]),
      ("3.1",#[``Green27.Sparse.proposition31,``Green27.Sparse.alphabet_large]),
      ("3.2",#[``Green27.Repair.Rectangle.Pieces.eight,``Green27.Repair.Rectangle.Pieces.cut]),
      ("3.3",#[``Green27.Sparse.Chart.crossing_classes,``Green27.Sparse.Graph.high_cover,``Green27.Repair.Rectangle.Paper.cover]),
      ("3.4",#[``Green27.Sparse.Chart.sharp_high_phase_bound,``Green27.Repair.Rectangle.Paper.incident]),
      ("4.1",#[``Green27.Sparse.extension41,``Green27.Sparse.extension_large]),
      ("5.1",#[``Green27.Repair.Rectangle.Exact.reduction,``Green27.Repair.Rectangle.Exact.output_two,``Green27.Repair.Rectangle.Exact.data,``Green27.Sparse.Tab.Strict.residual]),
      ("6.2",#[``Green27.Repair.repair_tree,``Green27.Repair.System.all_roots]),
      ("6.3",#[``Green27.Repair.root_estimate,``Green27.Repair.System.good_mass,``Green27.Repair.mass_proof]),
      ("7.1",#[``Green27.Repair.System.weighted_overlap,``Green27.Repair.System.weighted_bound]),
      ("8.1",#[``Green27.Repair.Rectangle.criterion,``Green27.Repair.Rectangle.Rows.triple,``Green27.Repair.Rectangle.Rows.signs_valid,``Green27.Repair.Rectangle.Rows.records_count,``Green27.Repair.Rectangle.Rows.missing_count]),
      ("8.2",#[``Green27.Repair.Rectangle.at_table,``Green27.Repair.Rectangle.simultaneous,``Green27.Repair.Rectangle.Exact.testing]),
      ("10.1",#[``Green27.Repair.Universal.fine_theorem,``Green27.Repair.Universal.rank_eq,``Green27.Repair.Universal.torsion_order,``Green27.Repair.Geometry.fine_cover]),
      ("10.2",#[``Green27.Repair.Duality.signed_sumsets,``Green27.Repair.Duality.prime_rectification]),
      ("10.3",#[``Green27.Repair.Robust.robust_packing,``Green27.Repair.Robust.power_packing,``Green27.Repair.Robust.D_spread]),
      ("11.1",#[``Green27.Repair.Selected.prune,``Green27.Repair.Selected.successors,``Green27.Repair.Selected.Frame.spread,``Green27.Repair.Selected.Frame.rank,``Green27.Repair.Selected.Table.On.bounded_of_freq]),
      ("11.2",#[``Green27.Repair.Selected.difference_tail]),
      ("11.3",#[``Green27.Repair.Selected.joint,``Green27.Repair.Selected.freiman_count,``Green27.Repair.Selected.dissociated_bound]),
      ("11.4",#[``Green27.Repair.Robust.approx_maps,``Green27.Repair.Robust.power_maps]),
      ("11.5",#[``Green27.Repair.Selected.balanced_bound,``Green27.Repair.Selected.least_prime]),
      ("11.6",#[``Green27.Repair.Selected.rectify,``Green27.Repair.Selected.growing_order,``Green27.Repair.Selected.midpoint]),
      ("12.1",#[``Green27.Repair.Layers.prime_layers,``Green27.Repair.Layers.prime_deficit,``Green27.Repair.Layers.projection_bounds,``Green27.Repair.Layers.within]),
      ("12.2",#[``Green27.Repair.Robust.obstruction_proof,``Green27.Repair.Layers.log_obstruction]),
      ("12.3",#[``Green27.Repair.Robust.Coding.integer_lifts,``Green27.Repair.Robust.large_examples])]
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
        (``Rectangle.Review.full_minimum,``Green27.Closure.Theorem11),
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
      logInfo m!"TRACE {start} reachable {visited} includes {required}"
    logInfo "WHOLE REVIEW PASSED"
