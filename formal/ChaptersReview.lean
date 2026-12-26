import Green27NewChapters
import Lean.Util.CollectAxioms

/- The old target is used unchanged. The theorem below exposes both clauses
and all quantifiers. Duplicated pair orientations disappear in the image. -/
namespace Green27.Repair
open Finset Green27.Sparse Additive
open scoped Classical
noncomputable section

def paperGrowth (n R : ℕ) (C : ℝ) {G : Type} [AddCommGroup G] (B : Finset G) :=
  ∀ h : ℕ, 1 ≤ h →
    let Y := {x : G | ∃ w : B → ℤ, (∑ i, (w i).natAbs) ≤ h ∧ (∑ i : B, w i • i.val)=x}
    Y.Finite ∧ Real.log (Y.ncard:ℝ) ≤ C*Real.sqrt n + C*R*Real.log (2*h:ℝ)

def paperRepeated {G : Type} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (x y : G) : Prop :=
  x ≠ y ∧ ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ x+y=u+v ∧ ¬ ((x=u ∧ y=v) ∨ (x=v ∧ y=u))

theorem paper_repeated_sums :
    ∀ δ σ K : ℝ, 0 < δ → δ < 1/2 → 0 < σ → σ ≤ 1/2 → 1 ≤ K →
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G) (R : ℕ),
      let n := A.card
      N ≤ n →
      (∀ v : G, v ≠ 0 → (A.filter fun x => x-v ∈ A).card ≤ R) →
      (R:ℝ) ≤ K*(n:ℝ)^(1/2-σ) →
      ((δ*(n:ℝ)^2 ≤ ((n.choose 2:ℕ):ℝ)-
        (A.offDiag.image fun z => z.1+z.2).card →
        ∃ B ⊆ A, δ*n/4 ≤ (B.card:ℝ) ∧ paperGrowth n R C B) ∧
       ((∀ x ∈ A, δ*n ≤ ((A.filter (paperRepeated A x)).card:ℝ)) → paperGrowth n R C A)) :=
  Selected.repeated_growth

#print axioms paper_repeated_sums
#print Additive.GrowthTarget
#print Selected.JointTarget
#print Selected.simultaneous
#print Selected.freimanR
#print Universal.Bound
#print Geometry.fine
#print Geometry.space
#print Geometry.solutions
#print Duality.rectified
#check Selected.difference_tail
#check Selected.joint
#check Selected.balanced_bound
#check Selected.freiman_count
#check Selected.dissociated_bound
#check Selected.least_prime
#check Selected.growing_order
#check Selected.midpoint
#check Layers.prime_layers
#check Layers.prime_deficit
#check Layers.projection_bounds
#check Layers.log_obstruction
end
end Green27.Repair

open Lean Elab Command Meta
set_option maxHeartbeats 200000000 in
run_cmd do
  liftTermElabM do
    let env ← getEnv
    let allowed := #[`propext, `Classical.choice, `Quot.sound]
    let endpoints := #[``Green27.Sparse.largeSet, ``Green27.Sparse.fixedLower,
      ``Green27.Sparse.theorem11, ``Green27.Sparse.green27, ``Green27.Checked.lower,
      ``Green27.Checked.allPrimes, ``Green27.Checked.minimum, ``Green27.Repair.mass_proof, ``Green27.Repair.repair_tree,
      ``Green27.Repair.Universal.fine_theorem,``Green27.Repair.Duality.signed_sumsets,
      ``Green27.Repair.Duality.prime_rectification,``Green27.Repair.Selected.repeated_growth,
      ``Green27.Repair.Selected.joint,``Green27.Repair.Selected.difference_tail]
    let mut growth : Array Name := #[]
    let mut trees : Array Name := #[]
    let mut members : NameSet := {}
    let mut modules : Array Name := #[]
    let mut proofs : Nat := 0
    let mut constants : Nat := 0
    let mut safeCount : Nat := 0
    for i in [:env.header.moduleNames.size] do
      let mod := env.header.moduleNames[i]!
      if mod != `Green27RepairAudit && mod != `Green27NewChapters then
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
    if modules.size != 2 then throwError "wrong module set"
    logInfo m!"DIRECT_REPAIR_PROOFS {trees}"
    logInfo m!"DIRECT_GROWTH_PROOFS {growth}"
    unless trees.contains ``Green27.Repair.repair_tree do throwError "positive control failed"
    unless growth.contains ``Green27.Repair.Selected.repeated_growth do throwError "missing proof of original growth target"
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
        (``Green27.Repair.repair_tree,``Green27.Repair.RepairTreeTarget),
        (``Green27.Repair.Selected.repeated_growth,``Green27.Repair.Additive.GrowthTarget),
        (``Green27.Repair.paper_repeated_sums,``Green27.Repair.Additive.GrowthTarget),
        (``Green27.Repair.Selected.joint,``Green27.Repair.Selected.JointTarget)] do
      let some (.thmInfo ci) := env.find? nm | throwError "not a theorem {nm}"
      unless ← withTransparency .all (isDefEq ci.type (mkConst goal)) do
        throwError "target mismatch {goal} {nm}"
      logInfo m!"TARGET {goal} VERIFIED {nm}"
    let mut queue := [``Green27.Repair.Selected.repeated_growth]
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
    for n in #[``Green27.Repair.repair_tree,``Green27.Repair.Geometry.volume_pack,
      ``Green27.Repair.Geometry.lift_exact,``Green27.Repair.Geometry.fine_cover,
      ``Green27.Repair.Duality.orthogonal,``Green27.Repair.Duality.signed_sumsets,
      ``Green27.Repair.Selected.successors,``Green27.Repair.Selected.prune,
      ``Green27.Repair.Selected.Frame.spread,``Green27.Repair.Selected.Frame.rank,
      ``Green27.Repair.Selected.Table.On.bounded,``Green27.Repair.Selected.transfer] do
      unless seen.contains n do throwError "missing mathematical dependency {n}"
      logInfo m!"GROWTH_USES {n}"
    if seen.contains ``Green27.Sparse.green27 || seen.contains ``Green27.Checked.minimum then
      throwError "unexpected use of the prime-field theorem"
    logInfo m!"CHECKED_CONSTANTS {constants}"
    logInfo m!"SAFE_CONSTANTS {safeCount}"
    logInfo m!"CHECKED_PROOFS {proofs}"
    logInfo m!"GROWTH_REACHABLE {visited}"
    logInfo "REPEATED SUMS AND JOINT TARGET VERIFIED"
