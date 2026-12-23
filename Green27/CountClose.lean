import Green27.CountBox
import Green27.Endpoint

namespace Green27.Sparse
open Finset

open Tab.Residual Green27.Closure

/-- No choice of a growing parameter remains. The threshold is fixed
before choosing the prime or the set. -/
theorem largeSet : LargeSetEstimate := by
  obtain ⟨n₀,H⟩ := Scale.huge_for sufficient
  refine ⟨priceK,price_pos,n₀,?_⟩
  intro p hp _ A nus hn
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨s,more⟩ := H _ hn
  by_contra! large
  have old : (3+4*Real.log 128)*Real.sqrt A.card < Real.log p :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right price_ge (Real.sqrt_nonneg _)) large
  obtain ⟨w⟩ := Tab.residual s nus old
  exact w.contradiction s more nus large

theorem fixedLower : FixedLower := lower_iff_large.mpr largeSet

/-- The two-sided statement for the minimum cardinality over all NUS
sets in ZMod p, for every odd prime p. -/
theorem theorem11 : Theorem11 := theorem11_iff_lower.mpr fixedLower

/-- Fully expanded conclusion in terms of the original minimum. -/
theorem green27 :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p : ℕ, p.Prime → 2 < p →
      c * (Real.log p)^2 ≤ (Green27.Closure.m p : ℝ) ∧
      (Green27.Closure.m p : ℝ) ≤ C * (Real.log p)^2 :=
  theorem11

#print axioms largeSet
#print axioms fixedLower
#print axioms theorem11
#print axioms green27
#check green27

end Green27.Sparse
