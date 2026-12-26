import Green27Critical
import Lean.Util.CollectAxioms

namespace Green27.EndpointCheck
open Finset Green27.Repair Green27.Repair.Critical
open scoped Classical
noncomputable section

/-- An independent statement with the difference counted in A × A. -/
def Claim : Prop :=
  ∀ δ K : ℝ, 0 < δ → 0 < K →
  ∃ (N : ℕ) (C : ℝ), 2 ≤ N ∧ 0 < C ∧
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G),
    let n := A.card
    N ≤ n →
    δ*(n:ℝ)^2 ≤ ((n.choose 2:ℕ):ℝ) -
      (A.offDiag.image (fun x => x.1+x.2)).card →
    (∀ v : G, v ≠ 0 → (((A ×ˢ A).filter fun z => z.1-z.2=v).card:ℝ) ≤
      K*Real.sqrt n/Real.log n) →
    ∃ B ⊆ A, δ*n/4 ≤ (B.card:ℝ) ∧
      let Y : Set G := {x | ∃ w : B → ℤ, (∑ i, (w i).natAbs) ≤ n ∧ (∑ i : B, w i • i.val) = x}
      Y.Finite ∧ Real.log (Y.ncard:ℝ) ≤ C*Real.sqrt n

theorem checked : Claim := by
  intro δ K p q
  obtain ⟨N,C,b,c,h⟩ := endpoint δ K p q
  refine ⟨N,C,b,c,?_⟩
  intro G _ _ A n m dense pairs
  exact h G A m dense (fun v hv => by rw [diff_card];exact pairs v hv)

theorem iff_target : Claim ↔ Target := by
  refine ⟨?_,?_⟩
  · intro h δ K p q
    obtain ⟨N,C,b,c,u⟩ := h δ K p q
    refine ⟨N,C,b,c,?_⟩
    intro G _ _ A n m dense pairs
    exact u G A m dense (fun v hv => by rw [← diff_card];exact pairs v hv)
  intro h δ K p q
  obtain ⟨N,C,b,c,u⟩ := h δ K p q
  refine ⟨N,C,b,c,?_⟩
  intro G _ _ A n m dense pairs
  exact u G A m dense (fun v hv => by rw [diff_card];exact pairs v hv)

#print Claim
#print Target
#print AllLengths
#print Additive.restricted
#print Additive.differences
#print Additive.growth
#print Green27.Sparse.Word
#print Flat
#print Critical.Exact
#print Room
#print Ready
#print Critical.near
#check pair_density
#print axioms checked
#print axioms iff_target
#print axioms endpoint
#print axioms all_lengths
end
end Green27.EndpointCheck

open Lean Elab Command Meta Green27.Repair Green27.Repair.Critical Green27.EndpointCheck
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
      unless #[`Green27RepairAudit, `Green27NewChapters, `Green27Critical].contains mod do continue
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
    unless modules == 3 do throwError "wrong project module set"
    logInfo m!"COUNT all {total} proofs {proofs}"
    for nm in #[``endpoint,``all_lengths,``pair_density,``Green27.EndpointCheck.checked,``iff_target,
        ``net_coarse,``Critical.cover,``halve,``overlap,``transfer,``enough,``exponential] do
      let some (.thmInfo _) := env.find? nm | throwError "not a theorem {nm}"
      let axs ← Lean.collectAxioms nm
      unless axs == allowed do throwError "endpoint axiom mismatch {nm} {axs}"
      logInfo m!"AXIOMS {nm} {axs}"
    for (nm,goal) in #[(``endpoint,``Critical.Target),(``all_lengths,``AllLengths),
        (``Green27.EndpointCheck.checked,``Claim)] do
      let some (.thmInfo ci) := env.find? nm | throwError "not a theorem {nm}"
      unless ← withTransparency .all (isDefEq ci.type (mkConst goal)) do
        throwError "target mismatch {goal} {nm}"
      logInfo m!"TARGET {goal} VERIFIED {nm}"
    for (start,required) in #[
        (``endpoint,#[``all_lengths,``transfer,``frame_flat,``entry_crit,``Critical.cover,``halve,``compress,``taylor,
          ``flat_dup,``exponential,``muted,``drift,``path_cap,``overlap,``coarse_aux,``net_coarse,
          ``Ensemble.variance,``Geometry.refine_lifts,``Duality.sumset_of_cover,``Selected.prune,
          ``Selected.Frame.rank,``Selected.Table.On.bounded]),
        (``pair_density,#[``deficit,``endpoint,``diff_card])] do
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
      for forbidden in #[``Green27.Sparse.green27,``Selected.repeated_growth,``Selected.joint,
          ``Selected.transfer,``repair_tree,``Universal.fine_theorem,``Duality.signed_sumsets] do
        if seen.contains forbidden then throwError "Unexpected dependence on {forbidden}"
      logInfo m!"TRACE no prior power-saving theorem for {start}"
      logInfo m!"TRACE {start} reachable {visited} includes {required}"
    logInfo "CRITICAL TARGETS VERIFIED"
