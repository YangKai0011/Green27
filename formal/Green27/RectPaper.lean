import Green27.RectRecords

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
open Green27.Sparse.Field

def AtTable : Prop :=
  ∀ K ε κ : ℝ, 0 < K → 0 < ε → 0 < κ →
    ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (n p : ℕ) [Fact p.Prime] (D : Finset (ZMod p)) (E : Type) [Fintype E]
        (T : Rows D E), N ≤ n → (n:ℝ)^(1-beta/2) < D.card → D.card ≤ n →
        Exact.TableBounds T → ∀ (M : Finset (ZMod p)) (h : ℕ) (F : E → ZMod p),
        FineBounds n M.card 0 h 1 1000 →
        (∀ e, Word M h (F e) ∧ (T.l e).val+(T.r e).val=(T.u e).val+(T.v e).val+F e) →
        let U := T.sys.roots Exact.plan.r (Exact.plan.L D)
        ((univ \ U).card:ℝ) ≤ C*(D.card:ℝ)^(1-beta/4) ∧
        ∀ L : Marks p, L.allowed n K →
          Real.log p ≤ C*Real.sqrt n ∨ Rows.Simultaneous U Subtype.val L n ε κ

theorem at_table : AtTable := by
  intro K ε κ k ep t
  let A := max 1000 K
  obtain ⟨J,C,cp,H⟩ := simultaneous Exact.params Exact.μ Exact.μp A ε κ
    (by unfold A;positivity) ep t
  obtain ⟨N,y⟩ := Scale.huge_for J
  refine ⟨N,C,cp,?_⟩
  intro n p hp D E i T hn gt le b M h F sz eq U
  obtain ⟨s,j⟩ := y n hn
  have m : J ≤ Fintype.card D := by
    rw [Fintype.card_coe]
    exact Nat.cast_le.mp (j.trans ((Real.rpow_le_rpow_of_exponent_le s.lt.le
      (by norm_num [gap,beta])).trans gt.le))
  have np := s.pos
  have mono {x : ℝ} (z : x ≤ A) {L : Marks p} (h : L.allowed n x) : L.allowed n A :=
    ⟨h.1.trans (mul_le_mul_of_nonneg_right z (by positivity)),
      h.2.1.trans (mul_le_mul_of_nonneg_right z (by positivity)),
      h.2.2.1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right z (by positivity))),
      h.2.2.2.trans (Real.rpow_le_rpow_of_exponent_le s.lt.le z)⟩
  let L₀ : Marks p := ⟨M,∅,h,1⟩
  have base : L₀.allowed n A := mono (le_max_left _ _) sz
  have a : T.Accurate Subtype.val F L₀ :=
    fun e => ⟨⟨_,0,(eq e).1,Word.empty,(add_zero _).symm⟩,(eq e).2⟩
  have v := H n p D E T m (by rwa [Fintype.card_coe]) (Exact.bounds b)
    (b.loss.trans (mul_le_mul_of_nonneg_right
      (show 30 ≤ A by unfold A; exact le_trans (by norm_num) (le_max_left _ _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))) Subtype.val F L₀
  have first := (v L₀ base base a).1
  rw [nV,Fintype.card_coe,show 1-Exact.μ/2=1-beta/4 by unfold Exact.μ;ring] at first
  exact ⟨first,fun L l => (v L base (mono (le_max_right _ _) l) a).2⟩
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.at_table
