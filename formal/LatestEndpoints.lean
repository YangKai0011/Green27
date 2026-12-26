import Green27RepairAudit
import Lean.Util.CollectAxioms

/- This is a direct restatement with the quantifier order, denominators, root
set, no-loss case, overlap test and separation threshold exposed. The proof
unpacks the theorem in the separate object. -/
namespace Green27.Repair
open Finset System
open scoped Classical
noncomputable section
theorem paper_check (a : Parameters) :
    ∃ (N : ℕ) (C E₀ η : ℝ), 0 < C ∧ 0 < E₀ ∧ 0 < η ∧
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (g : System V E),
    N ≤ Fintype.card V → g.Spreading a.B a.σ a.τ a.r →
    let m := (Fintype.card V : ℝ)
    let l := ⌈a.rate * Real.log m⌉₊
    let D := g.roots a.r l
    let J := (3^a.r-1)/2 + 3^a.r*l
    let goodTree := fun t : Tree V E => t.clean ∧ ∀ b x, m*g.span b x t.sup ≤ E₀
    ((univ \ D).card:ℝ) ≤ 4*↑(a.r+l:ℕ)*a.B^(a.r+l)*∑ x, g.loss x ∧
    ((∀ x, g.loss x = 0) → D = univ) ∧
    (∀ i ∈ D, 1/2 ≤ massOf (g.policy a.r l i) goodTree) ∧
    (∀ i ∈ D, ∀ T : Finset V, T.card ≤ 3^a.r*(2*l+1) →
      (∀ b x, m*g.span b x T ≤ E₀) →
      (g.policy a.r l i).E (keep goodTree (fun t =>
        (1+η*Real.sqrt m)^(t.sup ∩ T).card - 1)) /
          massOf (g.policy a.r l i) goodTree ≤ C*m^(-(a.σ-a.τ)/2)) ∧
    (∀ ε : ℝ, m^(-(a.σ-a.τ)/8) ≤ ε → ε ≤ 1 →
      ∀ (s : Signs V E) (w : Coeff V E) (F : Set (V → ℂ)),
      (∀ z ∈ F, (∀ i, ‖z i‖ = 1) ∧ ∀ x,
        (∑ j, g.p x j*‖z x-g.rhs s w z x j‖) ≤ ε/(16*(J:ℝ))) →
      (∀ z ∈ F, ∀ y ∈ F, z ≠ y → ∃ i ∈ D, ε ≤ ‖z i-y i‖) →
      F.Finite ∧ (F.ncard:ℝ) ≤ Real.exp (C*Real.sqrt m)) := by
  obtain ⟨N,E₀,η,C,ep,hp,cp,H⟩ := repair_tree a
  refine ⟨N,C,E₀,η,cp,ep,hp,?_⟩
  intro V E _ _ _ g hn sp
  obtain ⟨r,t,u,v⟩ := H V E g hn sp
  exact ⟨r,g.all_roots (by linarith [a.hb]) sp.cols a.r (a.L V),t,u,v⟩
#print axioms paper_check
end
end Green27.Repair

open Lean Elab Command Meta
#print Green27.Repair.Parameters
#print Green27.Repair.System
#print Green27.Repair.System.Spreading
#print Green27.Repair.System.good
#print Green27.Repair.System.roots
#print Green27.Repair.System.Enough
#print Green27.Repair.System.Overlaps
#print Green27.Repair.System.Pack
#print Green27.Repair.System.approximate
#print Green27.Repair.RepairTreeTarget
#print Green27.Repair.Additive.GrowthTarget
#print Green27.Repair.Additive.growth
#print Green27.Closure.Theorem11
#print axioms Green27.Checked.minimum
#print axioms Green27.Repair.repair_tree

set_option maxHeartbeats 200000000 in
run_cmd do
  liftTermElabM do
    let env ← getEnv
    let allowed := #[`propext, `Classical.choice, `Quot.sound]
    let endpoints := #[``Green27.Sparse.largeSet, ``Green27.Sparse.fixedLower,
      ``Green27.Sparse.theorem11, ``Green27.Sparse.green27, ``Green27.Checked.lower,
      ``Green27.Checked.allPrimes, ``Green27.Checked.minimum, ``Green27.Repair.mass_proof, ``Green27.Repair.repair_tree]
    let mut growth : Array Name := #[]
    let mut trees : Array Name := #[]
    let mut members : NameSet := {}
    let mut modules : Array Name := #[]
    let mut proofs : Nat := 0
    let mut constants : Nat := 0
    let mut safeCount : Nat := 0
    for i in [:env.header.moduleNames.size] do
      let mod := env.header.moduleNames[i]!
      if mod != `Green27RepairAudit then
        continue
      modules := modules.push mod
      for nm in env.header.moduleData[i]!.constNames do
        let some ci := env.find? nm | throwError "missing declaration {nm}"
        members := members.insert nm
        constants := constants+1
        if let .axiomInfo _ := ci then throwError "project axiom {nm}"
        if ci.isUnsafe then continue
        safeCount := safeCount+1
        unless ← isProp ci.type do continue
        proofs := proofs+1
        if ← withTransparency .all (isDefEq ci.type (mkConst ``Green27.Repair.RepairTreeTarget)) then
          trees := trees.push nm
        if ← withTransparency .all (isDefEq ci.type (mkConst ``Green27.Repair.Additive.GrowthTarget)) then
          growth := growth.push nm
        let axs ← Lean.collectAxioms nm
        for ax in axs do
          unless allowed.contains ax do throwError "unexpected axiom {ax} in {nm}"
    if modules.size != 1 then throwError "wrong module set"
    logInfo m!"DIRECT_REPAIR_PROOFS {trees}"
    logInfo m!"DIRECT_GROWTH_PROOFS {growth}"
    unless trees.contains ``Green27.Repair.repair_tree do throwError "positive control failed"
    for nm in endpoints do
      let some (.thmInfo ci) := env.find? nm | throwError "expected a theorem {nm}"
      unless ci.levelParams.isEmpty do throwError "unresolved levels for {nm}"
      let axs ← Lean.collectAxioms nm
      unless axs == allowed do throwError "endpoint axiom mismatch {nm} {axs}"
      logInfo m!"THEOREM {nm} AXIOMS {axs}"
    for (nm,goal) in #[(``Green27.Closure.upper_closed,``Green27.Closure.FixedUpper),
        (``Green27.Sparse.largeSet,``Green27.Closure.LargeSetEstimate),
        (``Green27.Sparse.fixedLower,``Green27.Closure.FixedLower),
        (``Green27.Sparse.theorem11,``Green27.Closure.Theorem11),
        (``Green27.Sparse.green27,``Green27.Closure.Theorem11),
        (``Green27.Checked.minimum,``Green27.Closure.Theorem11),
        (``Green27.Repair.mass_proof,``Green27.Repair.MassTarget),
        (``Green27.Repair.repair_tree,``Green27.Repair.RepairTreeTarget)] do
      let some (.thmInfo ci) := env.find? nm | throwError "not a theorem {nm}"
      unless ← withTransparency .all (isDefEq ci.type (mkConst goal)) do
        throwError "target mismatch {goal} {nm}"
      logInfo m!"TARGET {goal} VERIFIED {nm}"
    let mut queue := [``Green27.Repair.repair_tree]
    let mut seen : NameSet := {}
    let mut visited : Nat := 0
    for _ in [:constants+1] do
      let nm::rest := queue | break
      queue := rest
      let some ci := env.find? nm | throwError "missing {nm}"
      if ci.isUnsafe then throwError "unsafe dependency {nm}"
      visited := visited+1
      let mut deps := ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        deps := deps ++ value.getUsedConstants
      let localNames := deps.filter (fun n => members.contains n)
      if let .thmInfo _ := ci then
        logInfo m!"DEP {nm} {localNames}"
      for n in localNames do
        if seen.contains n then continue
        seen := seen.insert n
        queue := n::queue
    unless queue.isEmpty do throwError "unfinished traversal"
    for n in #[``Green27.Repair.root_estimate, ``Green27.Repair.System.sparse_loss,
      ``Green27.Repair.System.collide_tree,``Green27.Repair.System.good_mass,
      ``Green27.Repair.System.weighted_overlap,``Green27.Repair.System.conditional_bias,
      ``Green27.Repair.Ensemble.variance,``Green27.Repair.packing_of_overlap] do
      unless seen.contains n do throwError "missing mathematical dependency {n}"
      logInfo m!"REPAIR_USES {n}"
    if seen.contains ``Green27.Sparse.green27 || seen.contains ``Green27.Checked.minimum then
      throwError "unexpected use of the prime-field theorem"
    logInfo m!"CHECKED_CONSTANTS {constants}"
    logInfo m!"SAFE_CONSTANTS {safeCount}"
    logInfo m!"CHECKED_PROOFS {proofs}"
    logInfo m!"REPAIR_REACHABLE {visited}"
    logInfo "TWO ENDPOINTS VERIFIED"
