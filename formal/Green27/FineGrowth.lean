import Green27.FineDual

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
namespace Duality
variable {G : Type} [AddCommGroup G]
open Geometry Module System
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
theorem TestChar.zsmul (c : TestChar G) (x : G) (n : ℤ) :
    c.val (n • x) = c.val x ^ n := by
  cases n with
  | ofNat n => simpa using c.smul x n
  | negSucc n =>
    rw [zpow_negSucc,show Int.negSucc n • x = 0-((n+1:ℕ) • x) by simp,c.sub,c.zero,c.smul,one_div]

theorem TestChar.sum (c : TestChar G) {I : Type} (S : Finset I) (f : I → G) :
    c.val (∑ i ∈ S, f i) = ∏ i ∈ S, c.val (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [c.zero]
  | @insert a S h ih => rw [sum_insert h,prod_insert h,c.add,ih]

def respects (R : Set (V → ℤ)) (a : V → G) :=
  ∀ r ∈ R, ∑ i, r i • a i = 0

theorem TestChar.solution (c : TestChar G) {R : Set (V → ℤ)} {a : V → G}
    (h : respects R a) : (fun i => c.val (a i)) ∈ solutions R := by
  refine ⟨fun _ => c.unit _,fun r hr => ?_⟩
  have e := congrArg c.val (h r hr)
  simpa only [c.sum,c.zsmul,c.zero] using e

theorem turn_re {s : ℝ} (hs : |s| ≤ 1/16) : 1/2 ≤ (circle s).re := by
  have a := Complex.re_le_norm (1-circle s)
  rw [Complex.sub_re,Complex.one_re,norm_sub_rev,chord] at a
  have b := Real.abs_sin_le_abs (x:=Real.pi*s)
  rw [abs_mul,abs_of_pos Real.pi_pos] at b
  nlinarith [Real.pi_lt_four,Real.pi_pos,abs_nonneg s]

theorem ratio_sum {I : Type} [Fintype I] (c b : TestChar G) (a : I → G)
    (v : I → ℝ) (q : ∀ i, circle (v i) = c.val (a i)/b.val (a i)) (w : I → ℤ) :
    c.val (∑ i, w i • a i) / b.val (∑ i, w i • a i) = circle (∑ i, (w i:ℝ)*v i) := by
  simp only [c.sum,b.sum,c.zsmul,b.zsmul,circle_dot,q,div_zpow,prod_div_distrib]

theorem close_word [DecidableEq G] {A : Finset G} (c b : TestChar G) (h : ℕ) (hp : 1 ≤ h)
    (near : ∀ a ∈ A, ∃ v : ℝ, |v| ≤ 1/(16*(h:ℝ)) ∧ circle v = c.val a/b.val a)
    {x} (hx : Word A h x) : 1/2 ≤ (c.val x / b.val x).re := by
  obtain ⟨w,cap,rfl⟩ := hx
  choose v t s using fun a : A => near _ a.property
  rw [ratio_sum c b (fun a : A => a.val) v s w]
  apply turn_re
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have l : 0 < (h:ℝ) := by positivity
  refine (sum_le_sum (s:=univ) fun i _ => show |(w i:ℝ)*v i| ≤
    ((w i).natAbs:ℝ)*(1/(16*(h:ℝ))) by
      rw [abs_mul,Nat.cast_natAbs,Int.cast_abs]
      exact mul_le_mul_of_nonneg_left (t i) (abs_nonneg _)).trans ?_
  rw [← sum_mul,← Nat.cast_sum]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) (by positivity)).trans
    (le_of_eq (by field_simp))

theorem sumset_of_cover [DecidableEq G] {a : V → G} {R : Set (V → ℤ)}
    (h : ℕ) (hp : 1 ≤ h) {Q : ℝ}
    (cover : Cells (solutions R) Q (fine R h)) (rows : respects R a) :
    let Y : Set G := {x | Word (univ.image a) h x}
    Y.Finite ∧ (Y.ncard:ℝ) ≤ 4*Q := by
  intro Y
  obtain ⟨n,b,f,t⟩ := cover.partition
  let label (c : TestChar G) := f ⟨_,c.solution rows⟩
  apply extend_bound
  intro U hU
  refine le_trans (char_bound U label ?_) (mul_le_mul_of_nonneg_left b (by norm_num))
  intro c d e x hx
  obtain ⟨v,hv,a1,a2⟩ := t ⟨_,c.solution rows⟩ ⟨_,d.solution rows⟩ e
  refine close_word c d h hp ?_ (hU hx)
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  exact ⟨v i,a1 i,a2 i⟩
end Duality

namespace Duality
variable {G : Type} [AddCommGroup G]
open Geometry Module System
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
def sumCost (C m : ℝ) (q d h : ℕ) := C*(Real.sqrt m+q)+d*Real.log (C*h)

theorem log_bound {C m y : ℝ} {q d h : ℕ} (cp : 3 ≤ C) (mp : 1 ≤ m)
    (hp : 1 ≤ h) (yp : 0 ≤ y) (bound : y ≤ 4*cost C m q d h) :
    Real.log y ≤ sumCost (C+3) m q d h := by
  have u : 1 ≤ Real.sqrt m := Real.one_le_sqrt.mpr mp
  have hh : 1 ≤ (h:ℝ) := by exact_mod_cast hp
  have L : 1 ≤ (C+3)*h := by nlinarith
  have np : 0 ≤ Real.log ((C+3)*h) := Real.log_nonneg L
  rcases yp.eq_or_lt with e|e
  · rw [← e,Real.log_zero];unfold sumCost;positivity
  have t := Real.log_le_log e bound
  unfold cost at t
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_exp,Real.log_pow] at t
  have r := Real.log_le_log (by positivity : 0 < C*h)
    (show C*h ≤ (C+3)*h by nlinarith)
  unfold sumCost
  linarith only [t,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),
    mul_le_mul_of_nonneg_left r (Nat.cast_nonneg d (α:=ℝ)),u,Nat.cast_nonneg q (α:=ℝ)]

/-- The signed sumset estimate, including infinite ambient abelian groups. -/
theorem signed_sumsets (a : Parameters) :
    ∃ (N : ℕ) (C : ℝ), 3 ≤ C ∧
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (g : System V E),
      N ≤ Fintype.card V → g.Spreading a.B a.σ a.τ a.r →
      ∀ (s : Signs V E) (R : Set (V → ℤ)), includes R g s → short R →
      ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (b : V → G), respects R b →
      ∀ h : ℕ, 1 ≤ h →
      let Y : Set G := {x | Word (univ.image b) h x}
      Y.Finite ∧ Real.log (Y.ncard:ℝ) ≤
        sumCost C (nV V) (univ \ g.roots a.r (a.L V)).card (finrank ℝ (space R)) h := by
  obtain ⟨N,C,p,f⟩ := fine_cover a
  refine ⟨max N 1,C+3,by linarith,?_⟩
  intro V E _ _ _ g hn sp s R i z G _ _ b r h hp Y
  obtain ⟨l,v⟩ := max_le_iff.mp hn
  have m : 1 ≤ nV V := by unfold nV; exact_mod_cast v
  obtain ⟨fin,cap⟩ := sumset_of_cover h hp (f V E g l sp s R i z h hp) r
  exact ⟨fin,log_bound p m hp (Nat.cast_nonneg _) cap⟩
end Duality

end
end Green27.Repair
#print axioms Green27.Repair.Duality.ratio_sum
#print axioms Green27.Repair.Duality.close_word
#print axioms Green27.Repair.Duality.sumset_of_cover
#print axioms Green27.Repair.Duality.log_bound
#print axioms Green27.Repair.Duality.signed_sumsets
