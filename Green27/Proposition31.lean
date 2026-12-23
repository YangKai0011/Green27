import Green27.SparseEstimates
import Green27.Endpoint

/-! Proposition 3.1, with the height allowances and the ambient field fully quantified.
No graph, partition, marking, or approximation hypotheses are required here. -/
namespace Green27.Sparse
open Finset
noncomputable section

theorem Word.raise {G : Type*} [AddCommGroup G] [DecidableEq G]
    {S : Finset G} {h h' : ℕ} {x : G} (e : Word S h x) (le : h ≤ h') :
    Word S h' x := by
  obtain ⟨w,c,a⟩ := e
  exact ⟨w,c.trans le,a⟩

def Representation {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A C S₀ S₁ : Finset G) (h₀ h₁ : ℕ) : Prop :=
  ∀ x ∈ A, ∃ u ∈ C, ∃ v ∈ C, ∃ a b, Word S₀ h₀ a ∧ Word S₁ h₁ b ∧ x=u+v+(a+b)

def FineBounds (n s₀ s₁ h₀ h₁ : ℕ) (K : ℝ) : Prop :=
    (s₀ : ℝ) ≤ K*(n:ℝ)^(1/2-alpha+beta) ∧
    (s₁ : ℝ) ≤ K*(n:ℝ)^(1/2-xi) ∧
    (h₀ : ℝ) ≤ Real.exp (K*(n:ℝ)^beta) ∧
    (h₁ : ℝ) ≤ (n:ℝ)^K

/-- Raising both height caps to at least 1 avoids taking logarithms of zero. -/
theorem standard_bounds {n s₀ s₁ h₀ h₁ : ℕ} {K : ℝ} (hk : 0 < K)
    (hn : 2 ≤ n) (b : FineBounds n s₀ s₁ h₀ h₁ K) :
    Field.Allowance n s₀ s₁ (max h₀ 1) (max h₁ 1) (max K 1) := by
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have npos : (0:ℝ) < n := by linarith
  have pp : (0:ℝ) < max K 1 := lt_of_lt_of_le hk (le_max_left _ _)
  obtain ⟨m0,m1,a0,a1⟩ := b
  refine ⟨le_max_right _ _,by omega,by omega,
    m0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg npos.le _)),
    m1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg npos.le _)),?_,?_⟩
  · apply (Real.log_le_iff_le_exp (by exact_mod_cast (show 0 < max h₀ 1 by omega))).mpr
    rw [Nat.cast_max,Nat.cast_one]
    exact max_le (a0.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg npos.le _))))
      (Real.one_le_exp_iff.mpr (mul_nonneg pp.le (Real.rpow_nonneg npos.le _)))
  · rw [← Real.log_rpow npos]
    apply Real.log_le_log (by exact_mod_cast (show 0 < max h₁ 1 by omega))
    rw [Nat.cast_max,Nat.cast_one]
    exact max_le (a1.trans (Real.rpow_le_rpow_of_exponent_le n1 (le_max_left _ _)))
      (Real.one_le_rpow n1 pp.le)

open Field

/-- All parameters of the finite proof are supplied here. -/
theorem alphabet_large {p : ℕ} [Fact p.Prime]
    {A C S₀ S₁ : Finset (ZMod p)} {h₀ h₁ : ℕ} {K : ℝ}
    (s : Scale A.card) (hk : 0 < K) (hK : max K 1 ≤ (A.card:ℝ)^gap)
    (hn : NoUniqueSums A)
    (hc : (C.card:ℝ) ≤ (A.card:ℝ)^alphabetExp)
    (hb : FineBounds A.card S₀.card S₁.card h₀ h₁ K)
    (rep : Representation A C S₀ S₁ h₀ h₁) :
    Real.log p ≤ (3+4*Real.log 128)*Real.sqrt A.card := by
  classical
  have cl : Cost A.card (C.card:ℝ) alphabetExp := ⟨Nat.cast_nonneg _,hc⟩
  let F := univ.filter (fun f : ZMod p => ∃ a b, Word S₀ (max h₀ 1) a ∧
    Word S₁ (max h₁ 1) b ∧ f=a+b)
  have errors : Errors F S₀ S₁ (max h₀ 1) (max h₁ 1) :=
    fun _ he => (mem_filter.mp he).2
  have rp : ∀ x ∈ A, ∃ u ∈ C, ∃ v ∈ C, x-(u+v) ∈ F := by
    intro x hx
    obtain ⟨u,hu,v,hv,a,b,fa,fb,e⟩ := rep x hx
    exact ⟨u,hu,v,hv,mem_filter.mpr ⟨mem_univ _,a,b,fa.raise (le_max_left _ _),
      fb.raise (le_max_left _ _),by rw [e]; abel⟩⟩
  obtain ⟨cap,steps⟩ := cap_size s cl
  have orig := standard_bounds hk s.big hb
  exact (alphabet_finite hn rp errors orig.pos₀ orig.pos₁ le_rfl
    (qbound s).1 (pbound s).1 (sample_room s cl) (bins_pos s) cap steps
    (rad_bound s)).trans (gain s hK orig cl)

/-- The common constant of the fine-word assumptions precedes all primes,
sets and words. The conclusion has no unspecified lower threshold on n. -/
def Proposition31 : Prop :=
  ∀ K : ℝ, 0 < K → ∃ B : ℝ, 0 < B ∧ ∀ p : ℕ, p.Prime → 2 < p →
    ∀ A C S₀ S₁ : Finset (ZMod p), ∀ h₀ h₁ : ℕ,
      NoUniqueSums A →
      (C.card:ℝ) ≤ (A.card:ℝ)^alphabetExp →
      FineBounds A.card S₀.card S₁.card h₀ h₁ K →
      Representation A C S₀ S₁ h₀ h₁ →
      Real.log p ≤ B * Real.sqrt A.card

theorem proposition31 : Proposition31 := by
  intro K hk
  obtain ⟨N,large⟩ := Scale.huge_for (max K 1)
  let c : ℝ := 3+4*Real.log 128
  have cpos : 0 < c := by
    unfold c; linarith [Real.log_pos (by norm_num : (1:ℝ)<128)]
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨c+N*Real.log 4,by positivity,?_⟩
  intro p hp _ A C S₀ S₁ h₀ h₁ nus hc hb rep
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hn : N ≤ A.card
  · obtain ⟨s,hk'⟩ := large _ hn
    exact (alphabet_large s hk hk' nus hc hb rep).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.sqrt_nonneg _))
  have hle : (A.card:ℝ) ≤ N := by exact_mod_cast le_of_not_ge hn
  have hA : (1:ℝ) ≤ A.card := by exact_mod_cast (show 1 ≤ A.card from le_trans (by decide) nus.1)
  have hs : (1:ℝ) ≤ Real.sqrt A.card := by simpa using Real.sqrt_le_sqrt hA
  calc
    _ ≤ (A.card:ℝ)*Real.log 4 := Green27.Closure.elementary_log hp nus
    _ ≤ (N:ℝ)*Real.log 4 := mul_le_mul_of_nonneg_right hle h4.le
    _ ≤ c+N*Real.log 4 := le_add_of_nonneg_left cpos.le
    _ ≤ _ := by
      simpa using mul_le_mul_of_nonneg_left hs (show 0 ≤ c+N*Real.log 4 by positivity)

end
end Green27.Sparse

#print Green27.Sparse.FineBounds
#print Green27.Sparse.Representation
#print Green27.Sparse.Proposition31
#print axioms Green27.Sparse.alphabet_large
#print axioms Green27.Sparse.proposition31
