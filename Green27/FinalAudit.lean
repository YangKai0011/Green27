import Green27.FinalStatement
import Lean.Util.CollectAxioms

/-! This file inspects the compiled declarations. It contributes no mathematical
premise. The explicit statements can be checked without running this audit. -/

open Lean Elab Command Meta

#print Green27.SamePair
#print Green27.Repairs
#print Green27.NoUniqueSums
#print Green27.Closure.m
#print Green27.Closure.LargeSetEstimate
#print Green27.Closure.FixedLower
#print Green27.Closure.Theorem11
#print Green27.Sparse.largeSet
#print Green27.Sparse.fixedLower
#print Green27.Sparse.theorem11
#print Green27.Sparse.green27
#print Green27.Checked.lower
#print Green27.Checked.allPrimes
#print Green27.Checked.minimum
#print axioms Green27.Sparse.green27
#print axioms Green27.Checked.minimum

set_option maxHeartbeats 15000000 in
run_cmd do
  liftTermElabM do
    let env ← getEnv
    let allowed := #[`propext, `Classical.choice, `Quot.sound]
    let endpoints := #[``Green27.Sparse.largeSet, ``Green27.Sparse.fixedLower,
      ``Green27.Sparse.theorem11, ``Green27.Sparse.green27, ``Green27.Checked.lower,
      ``Green27.Checked.allPrimes, ``Green27.Checked.minimum]
    let mut members : NameSet := {}
    let mut modules : Array Name := #[]
    let mut proofs : Nat := 0
    let mut constants : Nat := 0
    let mut safeCount : Nat := 0
    for i in [:env.header.moduleNames.size] do
      let mod := env.header.moduleNames[i]!
      if !(`Green27).isPrefixOf mod && !#[`FiniteSimultaneousApproximation,`SmallIntegerModel,`OmittedDiagonal].contains mod then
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
        let axs ← Lean.collectAxioms nm
        for ax in axs do
          unless allowed.contains ax do throwError "unexpected axiom {ax} in {nm}"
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
        (``Green27.Checked.minimum,``Green27.Closure.Theorem11)] do
      let some (.thmInfo ci) := env.find? nm | throwError "not a theorem {nm}"
      unless ← withTransparency .all (isDefEq ci.type (mkConst goal)) do
        throwError "target mismatch {goal} {nm}"
      logInfo m!"TARGET {goal} VERIFIED {nm}"
    let mut queue := [``Green27.Checked.minimum]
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
    for n in #[``Green27.Sparse.largeSet, ``Green27.Sparse.fixedLower, ``Green27.Sparse.green27,
      ``Green27.Sparse.alphabet_large, ``Green27.Sparse.extension_large,
      ``Green27.Sparse.Tab.residual, ``Green27.Sparse.Tab.Residual.good_mass,
      ``Green27.Sparse.Tab.Residual.intersection, ``Green27.Sparse.Observe.variance,
      ``Green27.Sparse.Tab.Residual.all_codes] do
      unless seen.contains n do throwError "required mathematical step not reached {n}"
    logInfo m!"PROJECT_MODULES {modules.size} {modules}"
    logInfo m!"CHECKED_CONSTANTS {constants}"
    logInfo m!"SAFE_CONSTANTS {safeCount}"
    logInfo m!"CHECKED_PROOFS {proofs}"
    logInfo m!"REACHABLE_PROJECT_CONSTANTS {visited}"
    logInfo "CLOSURE VERIFIED"
