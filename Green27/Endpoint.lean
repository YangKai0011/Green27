import Green27.BinarySumset
import FiniteSimultaneousApproximation
import SmallIntegerModel
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
Endpoint audit for Green27_resolution.tex, Theorem 1.1.
The minimum is defined exactly as in the archived Green27/Minimum.lean.
We use a new namespace so that the audit does not depend on MainLower.
No witness or inequality is assumed in the definition of the minimum.
-/
namespace Green27.Closure
noncomputable section

def m (p : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ A : Finset (ZMod p), NoUniqueSums A ∧ A.card = n}

def FixedUpper : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, p.Prime → 2 < p →
    (m p : ℝ) ≤ C * (Real.log p)^2

def FixedLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, p.Prime → 2 < p →
    ∀ A : Finset (ZMod p), NoUniqueSums A →
      c * (Real.log p)^2 ≤ (A.card : ℝ)

def Theorem11 : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p : ℕ, p.Prime → 2 < p →
    c * (Real.log p)^2 ≤ (m p : ℝ) ∧ (m p : ℝ) ≤ C * (Real.log p)^2

def LargeSetEstimate : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ p : ℕ, p.Prime → 2 < p →
    ∀ A : Finset (ZMod p), NoUniqueSums A → n₀ ≤ A.card →
      Real.log p ≤ K * Real.sqrt A.card

theorem m_le {p : ℕ} {A : Finset (ZMod p)} (hA : NoUniqueSums A) :
    m p ≤ A.card := csInf_le' ⟨A,hA,rfl⟩

theorem attained {p : ℕ} (hprime : p.Prime) (hp : 2 < p) :
    ∃ A : Finset (ZMod p), NoUniqueSums A ∧ A.card = m p := by
  letI : Fact p.Prime := ⟨hprime⟩
  have h := (all_odd_prime_binary_construction hp).2.2.1
  have hne : {n : ℕ | ∃ B : Finset (ZMod p), NoUniqueSums B ∧ B.card = n}.Nonempty :=
    ⟨_, _, h, rfl⟩
  exact Nat.sInf_mem hne

theorem explicit_upper {p : ℕ} (hprime : p.Prime) (hp : 2 < p) :
    (m p : ℝ) ≤ (5 / (Real.log 2)^2) * (Real.log p)^2 := by
  letI : Fact p.Prime := ⟨hprime⟩
  obtain ⟨_, _, hA, bound⟩ := all_odd_prime_binary_construction hp
  have bh := (m_le hA).trans (bound.trans (min_le_right _ _))
  have hl : 1 ≤ Nat.log 2 p := binary_log_pos (by omega : 2 ≤ p)
  have hb : m p ≤ 5*(Nat.log 2 p)^2 := by
    nlinarith
  have hu : (m p : ℝ) ≤ 5 * (Nat.log 2 p : ℝ)^2 := by exact_mod_cast hb
  have hle : (2 : ℝ)^(Nat.log 2 p) ≤ (p : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : p ≠ 0)
  have hx := Real.log_le_log (by positivity) hle
  rw [Real.log_pow] at hx
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv := (le_div_iff₀ h2).mpr hx
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg (Nat.log 2 p) : (0 : ℝ) ≤ _) hdiv 2
  calc
    _ ≤ 5 * (Nat.log 2 p : ℝ)^2 := hu
    _ ≤ 5 * (Real.log p / Real.log 2)^2 :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = _ := by rw [div_pow]; ring

theorem upper_closed : FixedUpper := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨5 / (Real.log 2)^2, by positivity, fun _ hp h => explicit_upper hp h⟩

theorem elementary {p : ℕ} (hprime : p.Prime) {A : Finset (ZMod p)}
    (hA : NoUniqueSums A) : p ≤ 4^A.card := by
  letI : Fact p.Prime := ⟨hprime⟩
  by_contra! bad
  have hcard : 4 ^ Fintype.card A < p := by simpa using bad
  obtain ⟨t, ht, f, he, hs⟩ :=
    FiniteSimultaneousApproximation.exists_small_multiple
      (p := p) (fun a : A => (a : ZMod p)) 4 (by norm_num) hcard
  exact SmallIntegerModel.no_small_modular_model hA f t ht he (by simpa using hs)

theorem elementary_log {p : ℕ} (hprime : p.Prime) {A : Finset (ZMod p)}
    (hA : NoUniqueSums A) : Real.log p ≤ (A.card : ℝ) * Real.log 4 := by
  have hb : (p : ℝ) ≤ (4 : ℝ)^A.card := by exact_mod_cast elementary hprime hA
  have h := Real.log_le_log (by exact_mod_cast hprime.pos) hb
  rwa [Real.log_pow] at h

theorem theorem11_iff_lower : Theorem11 ↔ FixedLower := by
  constructor
  · rintro ⟨c, C, hc, _, h⟩
    refine ⟨c, hc, ?_⟩
    intro p hprime hp A hA
    exact (h p hprime hp).1.trans (by exact_mod_cast m_le hA)
  · rintro ⟨c, hc, h⟩
    obtain ⟨C, hC, hu⟩ := upper_closed
    refine ⟨c, C, hc, hC, ?_⟩
    intro p hprime hp
    obtain ⟨A, hA, hm⟩ := attained hprime hp
    have hl := h p hprime hp A hA
    rw [hm] at hl
    exact ⟨hl, hu p hprime hp⟩

theorem lower_iff_large : FixedLower ↔ LargeSetEstimate := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨(Real.sqrt c)⁻¹, by positivity, 0, ?_⟩
    intro p hprime hp A hA _
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have hs := Real.sqrt_le_sqrt (h p hprime hp A hA)
    rw [Real.sqrt_mul hc.le, Real.sqrt_sq hlog] at hs
    exact (le_inv_mul_iff₀ (Real.sqrt_pos_of_pos hc)).mpr hs
  · rintro ⟨K, hk, N, h⟩
    let D : ℝ := K + (N : ℝ) * Real.log 4
    have l4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hd : 0 < D := by unfold D; positivity
    refine ⟨(D^2)⁻¹, by positivity, ?_⟩
    intro p hprime hp A hA
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have hn : (1:ℝ) ≤ A.card := by exact_mod_cast (show 1 ≤ A.card from le_trans (by decide) hA.1)
    have bound : Real.log p ≤ D * Real.sqrt A.card := by
      by_cases hN : N ≤ A.card
      · have he : K ≤ D := by unfold D; exact le_add_of_nonneg_right (by positivity)
        exact (h p hprime hp A hA hN).trans
          (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))
      · have hle : (A.card:ℝ) ≤ N := by exact_mod_cast (le_of_not_ge hN)
        have hs : (1:ℝ) ≤ Real.sqrt A.card := by simpa using Real.sqrt_le_sqrt hn
        calc
          _ ≤ (A.card:ℝ) * Real.log 4 := elementary_log hprime hA
          _ ≤ (N:ℝ) * Real.log 4 := mul_le_mul_of_nonneg_right hle l4.le
          _ ≤ D := by unfold D; exact le_add_of_nonneg_left hk.le
          _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hs hd.le
    have hs := pow_le_pow_left₀ hlog bound 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hs
    exact (inv_mul_le_iff₀ (by positivity : (0:ℝ) < D^2)).mpr hs

theorem theorem11_iff_large : Theorem11 ↔ LargeSetEstimate :=
  theorem11_iff_lower.trans lower_iff_large

end
end Green27.Closure

#print axioms Green27.all_odd_prime_binary_construction
#print axioms Green27.Closure.explicit_upper
#print axioms Green27.Closure.upper_closed
#print axioms Green27.Closure.attained
#print axioms Green27.Closure.elementary
#print axioms Green27.Closure.elementary_log
#print axioms Green27.Closure.theorem11_iff_lower
#print axioms Green27.Closure.lower_iff_large
#print axioms Green27.Closure.theorem11_iff_large
