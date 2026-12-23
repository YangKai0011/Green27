import Green27.WeightRows

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def rho : ℝ := Real.exp (-(3000/beta))/14
def eta : ℝ := rho/(2*((edgeCap:ℝ)+1))
def gamma := eta * Real.sqrt w.massN

theorem rho_pos : 0 < rho := by unfold rho; positivity
theorem rho_lt : 14*rho ≤ 1 := by
  have b : Real.exp (-(3000/beta)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num [beta])
  unfold rho
  linarith
theorem eta_pos : 0 < eta := by
  have := rho_pos
  unfold eta
  positivity
theorem eta_small : 2*eta*((edgeCap:ℝ)+1) = rho := by
  unfold eta
  have k : (0:ℝ)<(edgeCap:ℝ)+1 := by positivity
  field_simp
theorem eta_two : 2*eta ≤ rho := by
  linarith only [eta_small, mul_nonneg eta_pos.le (Nat.cast_nonneg edgeCap (α:=ℝ))]
theorem eta_le : eta ≤ 1 := by linarith [eta_two,rho_lt]
theorem gamma_pos : 0 < w.gamma := mul_pos eta_pos
  (Real.sqrt_pos_of_pos (by exact_mod_cast w.size_pos))

theorem gamma_sq : w.gamma^2 = eta^2*w.massN := by
  rw [gamma,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
theorem gamma_le : w.gamma^2 ≤ w.massN := by
  rw [w.gamma_sq]
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀ eta_pos.le eta_le)
theorem gamma_exp (s : Scale A.card) : Cost A.card w.gamma (1/2) := by
  refine ⟨w.gamma_pos.le,?_⟩
  rw [← Real.sqrt_eq_rpow]
  exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) eta_le).trans
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr (w.bounds s).2))

structure SparseSet (T : Finset (ZMod p)) : Prop where
  size : T.card ≤ slots (len A.card) 3
  edge : ∀ z, w.span z T ≤ edgeCap

theorem thinT (s : Scale A.card) {T} (ok : w.SparseSet T) :
    Cost A.card T.card (9*gap) := (slot_cost s).smaller (Nat.cast_nonneg _) (Nat.cast_le.mpr ok.size)

theorem piece (s : Scale A.card) {T} (ok : w.SparseSet T) (z : ZMod p) :
    (∑ e ∈ w.graph z, w.extra T w.gamma e)/w.massN ≤ rho := by
  let H := ((w.graph z).filter fun e => ¬Disjoint (w.ends e) T).card
  have u : (H:ℝ) ≤ (T.card:ℝ) * deg A.card := by exact_mod_cast w.cap_touch z T
  have v := ((w.thinT s ok).prod (degree_cost s) s).smaller (Nat.cast_nonneg _) u
  have m : Cost A.card (Real.sqrt w.massN) (1/2) := by
    refine ⟨Real.sqrt_nonneg _,?_⟩
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (Nat.cast_le.mpr (w.bounds s).2)
  have p : 2 * Real.sqrt w.massN * H ≤ (w.massN:ℝ) :=
    (((((s.const (by norm_num : (0:ℝ)≤2) (by norm_num)).prod m s).prod v s).up s
      (b:=1-2*beta) (by norm_num [gap,beta])).2.trans (w.bounds s).1)
  rw [div_le_iff₀ (by exact_mod_cast w.size_pos)]
  refine (w.sum_extra w.gamma_pos.le _ _).trans ?_
  change 2*w.gamma*H + w.gamma^2*w.span z T ≤ _
  have u₁ : 2*w.gamma*H ≤ eta*w.massN := by
    unfold gamma
    linarith only [mul_le_mul_of_nonneg_left p eta_pos.le]
  have u₂ : w.gamma^2*w.span z T ≤ eta*w.massN*(edgeCap:ℝ) := by
    rw [w.gamma_sq]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_of_le_one eta_pos.le eta_le
      (by decide : (2:ℕ) ≠ 0)) (Nat.cast_nonneg _)) (Nat.cast_le.mpr (ok.edge z))
      (Nat.cast_nonneg _) (mul_nonneg eta_pos.le (Nat.cast_nonneg _))
  have t := congrArg (fun x : ℝ => x * w.massN) eta_small
  linarith only [u₁,u₂,t,mul_nonneg rho_pos.le (Nat.cast_nonneg w.massN (α:=ℝ))]

end Tab.Residual
end
#print axioms Tab.Residual.piece

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
theorem leak_bound (s : Scale A.card) {T} (ok : w.SparseSet T) (x) :
    w.leak T w.gamma x ≤ rho :=
  (w.leak_graph w.gamma_pos.le T x).trans (w.piece s ok x)

def lExp : ℝ := 0.50000000006

theorem leak_total (s : Scale A.card) {T} (ok : w.SparseSet T) :
    Cost A.card (∑ x, w.leak T w.gamma x) lExp := by
  refine ⟨sum_nonneg (fun x _ => w.leak_pos w.gamma_pos.le T x),?_⟩
  unfold leak
  rw [w.row_sum (w.extra T w.gamma),div_le_iff₀ (by exact_mod_cast w.size_pos)]
  refine (w.sum_extra w.gamma_pos.le _ _).trans ?_
  have h : ((w.rows.filter fun e => ¬Disjoint (w.ends e) T).card:ℝ) ≤
      T.card*(9*w.massN:ℝ) := by exact_mod_cast w.global_touch T
  have k := add_le_add
    (mul_le_mul_of_nonneg_left h (show 0 ≤ 2*w.gamma by have := w.gamma_pos; positivity))
    (mul_le_mul w.gamma_le (w.global_span s T) (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  refine k.trans ?_
  have c := w.thinT s ok
  have a := ((s.const (by norm_num : (0:ℝ) ≤ 18) (by norm_num)).prod
    (w.gamma_exp s) s).prod c s
  have b := (c.times 2 s).prod (s.npow entryExp) s
  have d := (a.sum b s (d:=lExp) (by norm_num [gap,lExp])
    (by norm_num [gap,lExp,entryExp])).2
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right d (Nat.cast_nonneg w.massN))

theorem spike_total (s : Scale A.card) {T} (ok : w.SparseSet T) :
    Cost A.card (∑ x, spike T w.gamma x) lExp := by
  unfold spike
  rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
  exact ((w.thinT s ok).prod (w.gamma_exp s) s).up s (by norm_num [lExp,gap])

theorem bump_le (s : Scale A.card) {T} (ok : w.SparseSet T) {f : ZMod p → ℝ} {u : ℝ}
    (p : 0 ≤ u) (hf : ∀ y, f y ≤ u) (x) :
    w.bump T w.gamma f x ≤ rho*u := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (w.leak_bound s ok x) p)
  unfold leak
  rw [mul_comm,← draw_mul]
  apply w.draw_mono
  intro j _
  rw [mul_comm u]
  exact mul_le_mul_of_nonneg_left (hf _) (w.extra_pos w.gamma_pos.le _ _)

end Tab.Residual
end
#print axioms Tab.Residual.leak_total
#print axioms Tab.Residual.spike_total
#print axioms Tab.Residual.bump_le

end Green27.Sparse
