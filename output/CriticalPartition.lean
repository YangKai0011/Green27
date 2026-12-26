import Green27Critical
set_option maxHeartbeats 1400000
namespace Green27.Repair.Endpoint
open Finset Green27.Sparse Green27.Sparse.Observe System Tab Geometry
open scoped Classical ComplexConjugate
noncomputable section
open Selected Additive Module Duality Universal
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable {δ K B d n : ℝ} {R : ℕ}

theorem sharp_rank {g : System V E} (f : Critical.Flat g B d)
    (W : Submodule ℝ (V → ℝ)) (w : g.compatible W) :
    (finrank ℝ W:ℝ) ≤ 3*nV V*d := by
  have dp := f.dp
  have v : (finrank ℝ W:ℝ) ≤ ((univ \ (univ : Finset V)).card:ℝ) +
      Fintype.card V * (d*3) := by
    apply dimension_off W univ (by positivity)
    intro u hu _ x
    have eu : |u x| ≤ g.M (fun j => |u j|) x := by
      calc
        _ = |u x| * (g.draw x).mass := by rw [f.full, mul_one]
        _ ≤ _ := by
          rw [← Law.const,M,draw_eq,draw_eq]
          refine sum_le_sum fun e _ => ?_
          by_cases z : g.p x e = 0
          · simp [z]
          exact mul_le_mul_of_nonneg_left (w u hu x e z) (g.nonneg _ _)
    have cap : ∑ y, (g.matrix x y)^2 ≤ d*3 := by
      refine (sum_le_sum (s:=univ) fun y _ => (show (g.matrix x y)^2 ≤ d*g.matrix x y by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (f.entry x y) (g.M_pos (fun _ => by split <;> norm_num) _))).trans ?_
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ dp
      have z := g.M_cap (f:=fun _ => 1) zero_le_one (fun _ => le_rfl) x
      simpa only [← g.apply_matrix,mul_one] using z
    rw [← g.apply_matrix] at eu
    have k := pow_le_pow_left₀ (abs_nonneg _) eu 2
    rw [sq_abs] at k
    have a := sum_mul_sq_le_sq_mul_sq univ (g.matrix x) (fun j => |u j|)
    simp only [sq_abs] at a
    exact k.trans (a.trans (mul_le_mul_of_nonneg_right cap (sum_nonneg fun _ _ => sq_nonneg _)))
  simp at v
  unfold nV
  linarith

theorem rate {m : ℝ} (dp : 0 < δ) (mp : 0 < m) (mn : m ≤ n) (rs : 1 ≤ R) :
    m*Critical.entry δ n R ≤ 16*R/δ := by
  have np := mp.trans_le mn
  have rr : (1:ℝ) ≤ R := by exact_mod_cast rs
  unfold Critical.entry
  refine le_trans (mul_le_mul_of_nonneg_right mn (by positivity)) ?_
  field_simp
  linarith

def Partition (L : Set (V → ℤ)) (c d : ℝ) : Prop :=
  finrank ℤ (GroupOf L) = finrank ℝ (space L) ∧
  (finrank ℝ (space L):ℝ) ≤ 3*nV V*d ∧
  Finite (Submodule.torsion ℤ (GroupOf L)) ∧
  Real.log (Nat.card (Submodule.torsion ℤ (GroupOf L)):ℝ) ≤ c*Real.sqrt (nV V) ∧
  ∀ h : ℕ, 1 ≤ h →
    ∃ t : ℕ, (t:ℝ) ≤ Real.exp (c*Real.sqrt (nV V))*(1+2*(h:ℝ))^finrank ℝ (space L) ∧
    ∃ p : solutions L → Fin t, ∀ z y, p z=p y → fine L h z.val y.val

theorem partition_of_net {g : System V E} (f : Critical.Flat g B d)
    {c : ℝ} (m : 1 ≤ nV V) (L : Set (V → ℤ)) (inc : includes L g (signs V E))
    (sh : short L) (a : Cells (solutions L) (Real.exp (c*Real.sqrt (nV V))) (closeOn univ)) :
    Partition L (c+3) d := by
  obtain ⟨ft,t⟩ := torsion_order a sh
  have cap : 4*Real.exp (c*Real.sqrt (nV V)) ≤ Real.exp ((c+3)*Real.sqrt (nV V)) := by
    have b : Real.log 4 + c*Real.sqrt (nV V) ≤ (c+3)*Real.sqrt (nV V) := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4), Real.one_le_sqrt.mpr m]
    simpa only [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<4)] using Real.exp_le_exp.mpr b
  refine ⟨rank_eq L,sharp_rank f _ (row_real inc),ft,?_,?_⟩
  · apply (Real.log_le_iff_le_exp (by exact_mod_cast Nat.card_pos)).mpr
    exact t.trans cap
  intro h hh
  apply Cells.partition
  apply (refine_lifts sh a h hh).mono _ (fun _ _ => id)
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg (nV V)])) (by positivity)

theorem critical_partition (bp : 3 ≤ B) (kp : 1 ≤ K) :
    ∃ (N : ℕ) (c : ℝ), 3 ≤ c ∧ ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E]
      (g : System V E) (d : ℝ), N ≤ Fintype.card V → Critical.Flat g B d →
      d*(Real.sqrt (nV V)*Real.log (nV V)) ≤ K →
      ∀ L : Set (V → ℤ), includes L g (signs V E) → short L → Partition L c d := by
  obtain ⟨M,ρ,η,ep,rp,small,u⟩ := Critical.room_for (by linarith : 3 ≤ 4*B) (by linarith : 1 ≤ 8*K)
  refine ⟨max M 4,(2+32/η+2000000*K)+3,by linarith [show 0 ≤ 32/η by positivity],?_⟩
  intro V E _ _ _ g d hn sp up L inc sh
  have m : 4 ≤ nV V := by unfold nV; exact_mod_cast (max_le_iff.mp hn).2
  have m3 : M ≤ Fintype.card (V × Bool) := by rw [Fintype.card_prod,Fintype.card_bool];omega
  have dbl := Critical.double_crit m sp.dp up
  rw [← Critical.twice_size] at dbl
  have r := u _ _ m3 (mul_nonneg (by norm_num) sp.dp) dbl
  exact partition_of_net sp (by linarith) L inc sh
    (Critical.cover g sp r small m up (S:=solutions L) (fun _ hz => Critical.from_rows inc hz))

end
end Green27.Repair.Endpoint
#print axioms Green27.Repair.Endpoint.critical_partition
#print axioms Green27.Repair.Endpoint.rate
