import Green27.WalkBound
import Green27.WalkTail

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)

def misses := ((w.T.D ×ˢ w.T.D) \ w.rows).card

/-- Retain the exact factor m when normalizing the number of missing rows. -/
theorem missing_sum (s : Scale A.card) :
    Cost A.card ((w.misses:ℝ)/w.massN) (1-0.99*beta) := by
  have h := w.T.pool_loss w.valid w.incl w.no
  have loss : (w.T.D \ w.I).card ≤ U A.card := by
    rw [w.keep]
    refine (card_le_card ?_).trans w.loss.le
    intro x hx
    by_contra no
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,no⟩)
  have u : Cost A.card (w.T.D \ w.I).card (1-beta) := by
    refine ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr loss).trans ?_⟩
    linarith [(u_bounds s).2.2,Real.rpow_nonneg s.pos.le (1-beta)]
  have v : Cost A.card (split A.card) (0.999999+gap) :=
    (s.round (a:=0.999999) (by norm_num)).2.2
  have b := (u.sum (s.const (by norm_num : (0:ℝ) ≤ 1) (by norm_num)) s
    (d:=1-beta+gap) le_rfl (by norm_num [beta,gap])).sum v s
    (d:=1-beta+2*gap) (by norm_num [beta,gap]) (by norm_num [beta,gap])
  have c := ((s.const (by norm_num : (0:ℝ) ≤ 10) (by norm_num)).prod b s).up s
    (b:=1-0.99*beta) (by norm_num [gap,beta])
  refine c.smaller (by positivity) ?_
  rw [div_le_iff₀ (by exact_mod_cast w.size_pos)]
  have k : w.misses ≤ 10*((w.T.D \ w.I).card+1+split A.card)*w.massN := by
    exact h.trans (by unfold massN; apply le_of_eq; ring)
  exact_mod_cast k

/-- The uniform-root loss is polynomially small on the remaining branch. -/
theorem missing_ratio (s : Scale A.card) (nus : NoUniqueSums A)
    (large : (3+4*Real.log 128)*Real.sqrt A.card < Real.log p) :
    Cost A.card ((w.misses:ℝ)/(w.massN:ℝ)^2) (-0.49*beta) := by
  rw [sq,← div_div]
  exact ((w.missing_sum s).over s (w.many s nus large).le).up s (by norm_num [beta])

end Tab.Residual
end
#print axioms Tab.Residual.missing_sum
#print axioms Tab.Residual.missing_ratio

end Green27.Sparse
