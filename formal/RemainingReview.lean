import Green27Remaining
import Lean.Util.CollectAxioms

/- Independent check of the quantified statements and project dependencies. -/
namespace Green27.Repair
open Finset System Robust Robust.Coding
open scoped Classical
noncomputable section
theorem paper10_3 :
    ∀ a : Parameters, ∃ (N : ℕ) (c C : ℝ), 0 < c ∧ 0 < C ∧
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (g : System V E),
      N ≤ Fintype.card V → g.Spreading a.B a.σ a.τ a.r → (∀ i, g.loss i=0) →
      ∀ (s : Signs V E) (w : Coeff V E) (ξ : ℝ), 0 < ξ → ξ ≤ 1 →
      ∀ S : Set (V → ℂ), (∀ z ∈ S, (∀ i, ‖z i‖ = 1) ∧
        ∀ i, (∑ j, g.p i j*(if z i = g.rhs s w z i j then 0 else 1)) ≤ c/Real.log (nV V)) →
        (∀ z ∈ S, ∀ y ∈ S, z ≠ y → ∃ i, ξ ≤ ‖z i-y i‖) →
        S.Finite ∧ Real.log (S.ncard:ℝ) ≤
          C*Real.sqrt (nV V)+C*D g s a.r*Real.log (2*nV V)*Real.log (2/ξ) :=
  robust_packing

theorem paper11_4 :
    ∀ δ σ K : ℝ, 0 < δ → δ < 1/2 → 0 < σ → σ ≤ 1/2 → 1 ≤ K →
    ∃ (N : ℕ) (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G) (R : ℕ),
        N ≤ A.card → Additive.differences A R → (R:ℝ) ≤ K*(A.card:ℝ)^(1/2-σ) →
        (∀ x : A, δ*A.card ≤ ((A.filter (Additive.repeated A x.val)).card:ℝ)) →
        ∀ (Q : ℕ) [NeZero Q], 2 ≤ Q →
        Real.log ((maps A Q c).card:ℝ) ≤ C*Real.sqrt A.card +
          C*R*Real.log (2*A.card:ℝ)*Real.log (2*Q:ℝ) :=
  approx_maps

theorem paper12_2 (b : ℝ) (hb : 0 < b) (ub : b < 1) :
    ∀ θ ε : ℝ, 0 < θ → 0 < ε → ∃ N : ℕ, ∀ (Q : ℕ) [Fact Q.Prime], N ≤ Q →
    let d := ⌊(Q:ℝ)/(Real.log Q)^(2*b)⌋₊
    let A := Layers.set (Layers.coeff Q d)
    let n := A.card
    5 ≤ Q ∧ 2 ≤ d ∧ d ≤ (Q-1)/2 ∧ n=d*Q ∧
    Additive.differences A d ∧ (∃ v, v ≠ 0 ∧ (Selected.freq A v).card=d) ∧
    (Real.sqrt n/(2*Real.log n^b) ≤ d ∧ (d:ℝ) ≤ 2*Real.sqrt n/Real.log n^b) ∧
    (d:ℝ) ≤ ε*Real.sqrt n ∧
    (∀ x ∈ A, (1-ε)*n ≤ ((A.filter (Additive.repeated A x)).card:ℝ)) ∧
    ∀ S ⊆ A, θ*n ≤ (S.card:ℝ) →
      (θ/8)*Real.sqrt n*(Real.log n)^(1-b) ≤ Real.log ((Layers.sumset S n).card:ℝ) :=
  obstruction_proof hb ub

def claim12 {G : Type} [AddCommGroup G] [DecidableEq G] (A : Finset G) (Q d : ℕ) :=
  A.card=d*Q ∧
  (∀ x ∈ A, ∀ u ∈ A, ∀ v ∈ A, x+x=u+v → x=u ∧ x=v) ∧
  (∀ x ∈ A, A.card ≤ 1000*(A.filter (Additive.repeated A x)).card) ∧
  Additive.differences A d ∧
  (∃ v, v ≠ 0 ∧ d ≤ 16*(Selected.freq A v).card) ∧
  ∀ h : ℕ, 1 ≤ h → h ≤ A.card → ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
    ∀ S ⊆ A, θ*A.card ≤ (S.card:ℝ) →
      (h+⌈θ*d⌉₊-1).choose (⌈θ*d⌉₊-1) ≤ (Layers.sumset S h).card

theorem paper12_3 :
    ∃ N : ℕ, ∀ (Q : ℕ) [Fact Q.Prime], N ≤ Q →
      ∀ d : ℕ, 2 ≤ d → d ≤ (Q-1)/2 →
        (∃ A : Finset ℤ, claim12 A Q d) ∧
        ∀ (p : ℕ) [Fact p.Prime], (4*(d*Q)*Q+1)^(d+2) < p →
          ∃ A : Finset (ZMod p), claim12 A Q d :=
  integer_lifts

#print Robust.op
#print Robust.linearRow
#print Robust.D
#print Robust.row
#print Robust.energy
#print Robust.maps
#print Robust.badPartners
#print Robust.partners
#print Layers.sumset
#print Coding.violation
#check Robust.power_maps
#check Robust.power_packing
#check Robust.large_examples
#check Robust.Coding.explicit_failure
#print axioms paper10_3
#print axioms paper11_4
#print axioms paper12_2
#print axioms paper12_3
end
end Green27.Repair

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
      unless #[`Green27RepairAudit, `Green27NewChapters, `Green27Remaining].contains mod do continue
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
    for nm in #[``robust_packing,``approx_maps,``obstruction_proof,``Coding.integer_lifts,
        ``large_examples,``power_packing,``power_maps,``paper10_3,``paper11_4,``paper12_2,``paper12_3] do
      let some (.thmInfo _) := env.find? nm | throwError "not a theorem {nm}"
      let axs ← Lean.collectAxioms nm
      unless axs == allowed do throwError "endpoint axiom mismatch {nm} {axs}"
      logInfo m!"AXIOMS {nm} {axs}"
    for (nm,goal) in #[(``Selected.repeated_growth,``Additive.GrowthTarget),
        (``repair_tree,``RepairTreeTarget),(``robust_packing,``Target),(``paper10_3,``Target),
        (``approx_maps,``MapTarget),(``paper11_4,``MapTarget),
        (``Coding.integer_lifts,``Coding.IntegerTarget),(``paper12_3,``Coding.IntegerTarget)] do
      let some (.thmInfo ci) := env.find? nm | throwError "not a theorem {nm}"
      unless ← withTransparency .all (isDefEq ci.type (mkConst goal)) do
        throwError "target mismatch {goal} {nm}"
      logInfo m!"TARGET {goal} VERIFIED {nm}"
    for (start,required) in #[
        (``robust_packing,#[``repair_tree,``subdivision,``decrease,``row_error]),
        (``approx_maps,#[``robust_packing,``root_apart,``error_transfer,``Selected.Frame.spread]),
        (``obstruction_proof,#[``Layers.prime_layers,``width_large,``width_scale,``Layers.log_obstruction]),
        (``Coding.integer_lifts,#[``RandomLift.simultaneous,``RandomLift.trials,``RandomLift.one_step,
          ``Coding.Model.lower,``Coding.Model.upper,``Coding.Model.many,``Coding.code_mod]),
        (``large_examples,#[``Coding.explicit_failure,``Coding.integer_lifts,``Coding.finite_words])] do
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
      if seen.contains ``Green27.Sparse.green27 then throwError "uses prime-field endpoint"
      logInfo m!"TRACE {start} reachable {visited} includes {required}"
    logInfo "REMAINING TARGETS VERIFIED"
