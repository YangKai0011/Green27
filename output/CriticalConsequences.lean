import CriticalJoint
set_option maxHeartbeats 1400000
namespace Green27.Repair.Endpoint
open Finset Green27.Sparse Green27.Sparse.Observe System Tab Geometry
open scoped Classical ComplexConjugate
noncomputable section
open Selected Additive Module Duality Universal
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {K C a : ℝ} {S : Finset G} {n R p : ℕ}
theorem absorb_log (cp : 0 < C) (m : 2 ≤ n) (up : (R:ℝ)*Real.log n ≤ K*Real.sqrt n) :
    C*Real.sqrt n + C*R*Real.log (2*n:ℝ) ≤ C*(1+2*K)*Real.sqrt n := by
  have l : (2:ℝ) ≤ n := by exact_mod_cast m
  have nt : (0:ℝ) < n := by linarith
  rw [Real.log_mul (by norm_num) nt.ne']
  have q := Real.log_le_log (by norm_num : (0:ℝ)<2) l
  linarith only [mul_le_mul_of_nonneg_left up cp.le,
    mul_le_mul_of_nonneg_left q (show 0 ≤ C*R by positivity)]

theorem dissociated_limit (q : simultaneous n R C S) (cp : 0 < C) (m : 2 ≤ n)
    (up : (R:ℝ)*Real.log n ≤ K*Real.sqrt n) (sz : S.card ≤ n)
    {D : Finset G} (d : D ⊆ S) (u : dissociated D) :
    (D.card:ℝ) ≤ (C*(1+2*K)/Real.log 2)*Real.sqrt n := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (Real.log_pos (by norm_num))]
  exact (diss_bound cp (by omega) sz q.1 d u).trans (absorb_log cp m up)

theorem polynomial_order [Fact p.Prime] {A : Finset (ZMod p)} (q : simultaneous n R C A)
    (cp : 0 < C) (m : 2 ≤ n) (ap : 0 < a) (up : (R:ℝ)*Real.log n ≤ K*Real.sqrt n)
    (bound : C*(1+(1+a)*K)*Real.sqrt n < Real.log p) :
    rectified A ⌊(n:ℝ)^a⌋₊ := by
  let h := ⌊(n:ℝ)^a⌋₊
  have l : (2:ℝ) ≤ n := by exact_mod_cast m
  have np : (0:ℝ) < n := by linarith
  have hh : 1 ≤ h := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow (by linarith) ap.le)
  have t := Real.log_le_log (show 0 < (h:ℝ) by positivity) (Nat.floor_le (by positivity : 0 ≤ (n:ℝ)^a))
  rw [Real.log_rpow np] at t
  have e : Real.log (2*h:ℝ) ≤ (1+a)*Real.log n := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_log (by norm_num) l]
  apply rectify q hh
  refine lt_of_le_of_lt ?_ bound
  linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ C*R by positivity),
    mul_le_mul_of_nonneg_left up (show 0 ≤ C*(1+a) by positivity)]

theorem balanced_prime [Fact p.Prime] {A : Finset (ZMod p)} (q : simultaneous n R C A)
    (cp : 0 < C) (m : 2 ≤ n) (up : (R:ℝ)*Real.log n ≤ K*Real.sqrt n)
    (b : balanced A) : Real.log p ≤ C*(1+2*K)*Real.sqrt n := by
  have l : (2:ℝ) ≤ n := by exact_mod_cast m
  have e := Real.log_le_log (by norm_num : (0:ℝ)<4) (by linarith : 4 ≤ 2*(n:ℝ))
  refine (Selected.midpoint b q).trans (le_trans ?_ (absorb_log cp m up))
  linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ C*R by positivity)]

theorem partner_deficit (A : Finset G) {δ : ℝ}
    (full : ∀ x ∈ A, δ*A.card ≤ ((A.filter (repeated A x)).card:ℝ)) :
    δ/4*(A.card:ℝ)^2 ≤ (↑(A.card.choose 2):ℝ)-(restricted A).card := by
  have a : 4*((restricted A).card:ℝ)+(Critical.duplicate A).card ≤ 4*(A.card.choose 2:ℝ) := by
    exact_mod_cast Critical.deficit A
  have eq : ∑ x ∈ A, (A.filter (repeated A x)).card = (Critical.duplicate A).card := by
    have h := sum_card_fiberwise_eq_card_filter (Critical.duplicate A) A Prod.fst
    have ok : ∀ p ∈ Critical.duplicate A, p.1 ∈ A := fun p hp => (mem_offDiag.mp (mem_filter.mp hp).1).1
    rw [filter_eq_self.mpr ok] at h
    rw [← h]
    refine sum_congr rfl (fun x hx => ?_)
    apply card_bij (fun y _ => (x,y))
    · intro y hy
      obtain ⟨m,r⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx,m,r.1⟩,r⟩,rfl⟩
    · intro a _ b _ e
      exact congrArg Prod.snd e
    · rintro ⟨u,y⟩ h
      obtain ⟨m,e⟩ := mem_filter.mp h
      change u=x at e
      subst u
      obtain ⟨f,r⟩ := mem_filter.mp m
      exact ⟨y,mem_filter.mpr ⟨(mem_offDiag.mp f).2.1,r⟩,rfl⟩
  have h := sum_le_sum full
  rw [sum_const,nsmul_eq_mul,← Nat.cast_sum,eq] at h
  linarith only [a,h]

theorem upper_n {δ : ℝ} (dp : 0 < δ) (du : δ < 1/2) (kp : 1 ≤ K) :
    ∃ (N : ℕ) (C : ℝ), 2 ≤ N ∧ 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G) (R : ℕ),
      N ≤ A.card → differences A R → (R:ℝ)*Real.log A.card ≤ K*Real.sqrt A.card →
      (∀ x ∈ A, δ*A.card ≤ ((A.filter (repeated A x)).card:ℝ)) →
      Real.log ({x | Word A A.card x}.ncard:ℝ) ≤ C*Real.sqrt A.card := by
  obtain ⟨N,C,n2,cp,t⟩ := Critical.all_lengths δ K dp du kp
  refine ⟨N,C*(1+2*K),n2,mul_pos cp (by linarith),?_⟩
  intro G _ _ A R hn ds cap full
  have n := n2.trans hn
  exact (((t G A R hn ds cap).2 full) A.card (by omega)).2.trans (absorb_log cp n cap)
end
end Green27.Repair.Endpoint
#print axioms Green27.Repair.Endpoint.dissociated_limit
#print axioms Green27.Repair.Endpoint.polynomial_order
#print axioms Green27.Repair.Endpoint.balanced_prime
#print axioms Green27.Repair.Endpoint.partner_deficit
#print axioms Green27.Repair.Endpoint.upper_n
