import CriticalConsequences
set_option maxHeartbeats 1500000
namespace Green27.Repair.Details
open Finset Green27.Sparse Selected Selected.Table Additive
open scoped Classical
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E]

/-- One legal deletion, with a threshold not depending on the surviving set. -/
def Step (edges : Finset E) (ends : E → Finset V) (t : ℝ) (U W : Finset V) :=
  ∃ x ∈ U, W = U.erase x ∧ ((through (retained edges ends U) ends x).card:ℝ) < t

theorem pruning_path (A : Finset V) (edges : Finset E) (ends : E → Finset V)
    (inside : ∀ e ∈ edges, ends e ⊆ A)
    (four : ∀ e ∈ edges, (ends e).card = 4)
    (linear : ∀ S ⊆ A, ∀ x ∈ S, (through (retained edges ends S) ends x).card ≤ 2*S.card)
    (δ : ℝ) (dp : 0 < δ) (small : δ ≤ 1)
    (dense : δ*A.card^2/2 ≤ (edges.card:ℝ))
    (S : Finset V) (path : Relation.ReflTransGen (Step edges ends (δ*A.card/4)) A S) :
    δ*A.card/4 ≤ (S.card:ℝ) := by
  let rate := δ*A.card/4
  let potential (W : Finset V) := ((retained edges ends W).card:ℝ)-rate*W.card
  have invariant : S ⊆ A ∧ potential A ≤ potential S := by
    induction path with
    | refl => exact ⟨Subset.rfl,le_rfl⟩
    | @tail U W _ step ih =>
      obtain ⟨x,hx,rfl,low⟩ := step
      refine ⟨(erase_subset _ _).trans ih.1,ih.2.trans ?_⟩
      have h : ((retained edges ends (U.erase x)).card:ℝ) +
          (through (retained edges ends U) ends x).card = (retained edges ends U).card := by
        exact_mod_cast Selected.delete edges ends U x
      have b : ((U.erase x).card:ℝ) + 1 = U.card := by exact_mod_cast card_erase_add_one hx
      change _ < rate at low
      unfold potential
      linarith only [h,low,congrArg (fun y : ℝ => rate*y) b]
  obtain ⟨sub,lb⟩ := invariant
  have surv : δ*A.card^2/4 ≤ ((retained edges ends S).card:ℝ) := by
    have h : retained edges ends A = edges := filter_eq_self.mpr inside
    unfold potential at lb
    rw [h] at lb
    have u : 0 ≤ rate*S.card := by unfold rate; positivity
    unfold rate at u lb
    linarith only [lb,u,dense]
  let T := retained edges ends S
  have sum : 4*T.card ≤ S.card*(2*S.card) := by
    have e : ∑ x ∈ S, (through T ends x).card = ∑ i ∈ T, (ends i).card := by
      simp only [through,card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [← card_filter]
      congr 1
      ext x
      simp only [mem_filter]
      exact and_iff_right_of_imp (fun h => (mem_filter.mp hi).2 h)
    have k := sum_le_sum (s:=S) (fun x hx => linear S sub x hx)
    change (∑ x ∈ S, (through T ends x).card) ≤ _ at k
    have g : (∑ i ∈ T, (ends i).card) = ∑ _i ∈ T, 4 :=
      sum_congr rfl fun i hi => four i (mem_filter.mp hi).1
    rw [e,g,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_comm T.card] at k
    exact k
  have ss : 4*(T.card:ℝ) ≤ S.card*(2*(S.card:ℝ)) := by exact_mod_cast sum
  change δ*A.card^2/4 ≤ (T.card:ℝ) at surv

  have v : (δ*(A.card:ℝ))^2 ≤ δ*(A.card:ℝ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right small (show 0 ≤ δ*(A.card:ℝ)^2 by positivity)]
  by_contra! z
  nlinarith only [v,ss,surv,mul_self_lt_mul_self (Nat.cast_nonneg _ (α:=ℝ)) z]
variable {δ K : ℝ} {G : Type} [AddCommGroup G] [DecidableEq G]
def tail (A : Finset G) (r : ℝ) :=
  ((A ×ˢ A).image fun p => p.1-p.2).filter fun v => v ≠ 0 ∧ r < ((Selected.freq A v).card:ℝ)

theorem real_cutoff (dp : 0 < δ) (du : δ < 1/2) (kp : 1 ≤ K) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G) (r : ℝ),
      N ≤ A.card → 1 ≤ r → r ≤ K*Real.sqrt A.card/Real.log A.card →
      δ*(A.card:ℝ)^2 ≤ ((A.card.choose 2:ℕ):ℝ)-(restricted A).card →
      δ*(A.card:ℝ)^2/4 ≤ (↑(∑ v ∈ tail A r, (Selected.freq A v).card^2):ℝ) ∨
        ∃ S ⊆ A, δ*A.card/4 ≤ (S.card:ℝ) ∧ ∀ h : ℕ, 1 ≤ h →
          Real.log ({x | Word S h x}.ncard:ℝ) ≤ C*Real.sqrt A.card+C*r*Real.log (2*h:ℝ) := by
  obtain ⟨N,C,cp,u⟩ := Endpoint.difference_tail dp du kp
  refine ⟨max 2 N,C,cp,?_⟩
  intro G _ _ A r m rp cap den
  have ep : 0 ≤ r := by linarith
  have logp : 0 < Real.log A.card := Real.log_pos (by exact_mod_cast (by omega : 1 < A.card))
  have cut : tail A r = heavy A ⌊r⌋₊ := by
    unfold tail heavy
    apply filter_congr
    intro x _
    rw [Nat.floor_lt ep]
  rw [cut]
  rcases u G A ⌊r⌋₊ (by omega) ((le_div_iff₀ logp).mp ((Nat.floor_le ep).trans cap)) den with e|⟨S,sub,sz,g⟩
  · exact .inl e
  refine .inr ⟨S,sub,sz,?_⟩
  intro h hh
  have hp : (1:ℝ) ≤ h := by exact_mod_cast hh
  exact (g h hh).2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.floor_le ep) cp.le) (Real.log_nonneg (by linarith))))
end
end Green27.Repair.Details
#print axioms Green27.Repair.Details.pruning_path
#print axioms Green27.Repair.Details.real_cutoff
