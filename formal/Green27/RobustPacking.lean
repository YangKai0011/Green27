import Green27.RobustCells

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
def J (a : Parameters) := (3:ℝ)^a.r*(a.rate+2)
def tolerance (a : Parameters) := 1/(512*J a+64*4^a.r)
theorem J_pos (a : Parameters) : 0 < J a := by have := a.pos;unfold J;positivity
theorem tol_pos (a : Parameters) : 0 < tolerance a := by
  have := J_pos a;unfold tolerance;positivity

theorem tests_le (a : Parameters) (m : 4 ≤ nV V) :
    (tests a.r (a.L V):ℝ) ≤ J a * Real.log (nV V) ∧ 1 ≤ Real.log (nV V) := by
  have t : 1 ≤ Real.log (nV V) := by
    refine le_trans ?_ (Real.log_le_log (by norm_num) m)
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [half_log]
  have b := (Nat.ceil_lt_add_one (show 0 ≤ a.rate*Real.log (nV V) from
    mul_nonneg a.pos.le (by linarith)))
  have p : (((3^a.r-1)/2:ℕ):ℝ) ≤ (3:ℝ)^a.r := by
    exact_mod_cast (by exact (Nat.div_le_self _ _).trans (Nat.sub_le _ _) : ((3:ℕ)^a.r-1)/2 ≤ (3:ℕ)^a.r)
  refine ⟨?_,t⟩
  unfold tests J Parameters.L lengthAt
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  linarith only [p,mul_le_mul_of_nonneg_left
    (show 1+(⌈a.rate*Real.log (nV V)⌉₊:ℝ) ≤ (a.rate+2)*Real.log (nV V) by linarith)
    (show 0 ≤ (3:ℝ)^a.r by positivity)]

theorem tol_spec (a : Parameters) (m : 4 ≤ nV V) :
    let δ := tolerance a/Real.log (nV V)
    0 ≤ δ ∧ 4^a.r*(8*δ) ≤ 1/8 ∧ 2*δ ≤ (1/16)/(16*(tests a.r (a.L V):ℝ)) := by
  intro δ
  obtain ⟨l,u⟩ := tests_le a m
  have tp := tol_pos a
  have jp := J_pos a
  have logp : 0 < Real.log (nV V) := by linarith
  have hp : 0 < (tests a.r (a.L V):ℝ) := by
    have e := tests_pos a.hr (a.L V)
    rw [Shape.plan_steps] at e
    unfold tests;exact_mod_cast e
  refine ⟨by unfold δ;positivity,?_,?_⟩
  · have k : δ ≤ 1/(64*4^a.r) :=
      (div_le_self tp.le u).trans (one_div_le_one_div_of_le (by positivity) (by linarith))
    rw [le_div_iff₀ (by positivity)] at k
    linarith
  rw [le_div_iff₀ (by positivity)]
  have k : δ*(J a*Real.log (nV V)) ≤ 1/512 := by
    unfold δ tolerance;field_simp;linarith [show 0 < (4:ℝ)^a.r by positivity]
  linarith only [k,mul_le_mul_of_nonneg_left l (show 0 ≤ δ by unfold δ;positivity)]

variable (g : System V E) (s : Signs V E)
theorem log_factor {r : ℕ} (m : 4 ≤ nV V) :
    Real.log (factor g s r) ≤ 130*D g s r*Real.log (2*nV V) := by
  have d := D_lower g s r
  have q : (count g s r:ℝ) ≤ 65*D g s r := by
    unfold count
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 64*D g s r by linarith)]
  have a : Real.log (1+2*nV V) ≤ 2*Real.log (2*nV V) := by
    rw [two_mul (Real.log _),← Real.log_mul (by linarith : 2*nV V ≠ 0) (by linarith)]
    exact Real.log_le_log (by linarith) (by nlinarith)
  rw [factor,Real.log_pow]
  linarith only [mul_le_mul q a (Real.log_nonneg (by linarith)) (by linarith)]
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.tol_spec
#print axioms Green27.Repair.Robust.log_factor

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable (g : System V E) (s : Signs V E)
def limit (C m d ξ : ℝ) := C*Real.sqrt m+C*d*Real.log (2*m)*Real.log (2/ξ)
def separated (S : Set (V → ℂ)) (ξ : ℝ) :=
  ∀ z ∈ S, ∀ y ∈ S, z ≠ y → ∃ i, ξ ≤ ‖z i-y i‖

def Target : Prop :=
  ∀ a : Parameters, ∃ (N : ℕ) (c C : ℝ), 0 < c ∧ 0 < C ∧
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (g : System V E),
      N ≤ Fintype.card V → g.Spreading a.B a.σ a.τ a.r → (∀ i, g.loss i=0) →
      ∀ (s : Signs V E) (w : Coeff V E) (ξ : ℝ), 0 < ξ → ξ ≤ 1 →
      ∀ S : Set (V → ℂ), (∀ z ∈ S, sparse g s w (c/Real.log (nV V)) z) →
        separated S ξ → S.Finite ∧ Real.log (S.ncard:ℝ) ≤ limit C (nV V) (D g s a.r) ξ

theorem robust_packing : Target := by
  intro a
  obtain ⟨N,_,_,B,_,_,bp,h⟩ := repair_tree a
  obtain ⟨k,u⟩ := large_for (by have := a.dp;positivity : 0 < a.Δ/8) 16
  refine ⟨max 4 (max N k),tolerance a,B+520,tol_pos _,by positivity,?_⟩
  intro V E _ _ _ g n sp loss s w ξ p l S sat sep
  obtain ⟨m,v⟩ := max_le_iff.mp n
  obtain ⟨n1,n2⟩ := max_le_iff.mp v
  have m4 : 4 ≤ nV V := by unfold nV;exact_mod_cast m
  have mp : 0 < nV V := by linarith
  obtain ⟨dp,sm,j⟩ := tol_spec a m4
  have ok : nV V^(-a.Δ/8) ≤ 1/16 := by
    rw [neg_div,Real.rpow_neg mp.le,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (u _ n2).2
  have init := coarse_cells g s a sp loss (h V E g n1 sp).2.2.2 ok j sat
  have c := subdivision g s mp loss dp sm sat init (depth ξ)
  obtain ⟨fin,b⟩ := cardinal c (depth_ok p l).1 (fun z hz => (sat z hz).1) sep
  refine ⟨fin,?_⟩
  have q := D_lower g s a.r
  have logx := Real.log_nonneg (show 1 ≤ 2/ξ from (le_div_iff₀ p).mpr (by linarith))
  have logm := Real.log_nonneg (by linarith : 1 ≤ 2*nV V)
  unfold limit
  by_cases e : S.ncard = 0
  · rw [e,Nat.cast_zero,Real.log_zero];positivity
  have fp : 1 ≤ factor g s a.r := one_le_pow₀ (by linarith)
  have r := Real.log_le_log (by positivity : 0 < (S.ncard:ℝ)) b
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_pow] at r
  refine r.trans (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)) ?_)
  have q' := mul_le_mul (depth_ok p l).2 (log_factor g s (r:=a.r) m4)
    (Real.log_nonneg fp) (by positivity)
  linarith only [q',show 0 ≤ B*D g s a.r*Real.log (2*nV V)*Real.log (2/ξ) by positivity]
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.robust_packing
