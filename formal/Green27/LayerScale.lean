import Green27.RobustMaps

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
open Layers
variable {b θ ε : ℝ} {Q d : ℕ}
def width (b : ℝ) (Q : ℕ) := ⌊(Q:ℝ)/(Real.log Q)^(2*b)⌋₊

theorem width_large (p : 0 < b) (u : b < 1) (M : ℝ) :
    ∃ N : ℕ, ∀ Q : ℕ, N ≤ Q → 5 ≤ Q ∧ M ≤ (width b Q:ℝ) ∧ 2 ≤ width b Q ∧
      width b Q ≤ (Q-1)/2 ∧ 2 ≤ (Real.log Q)^b := by
  obtain ⟨n,h⟩ := large_for (by norm_num : (0:ℝ)<1/2) (16*(max M 2+1))
  obtain ⟨k,hk⟩ := exists_nat_gt (Real.exp ((2:ℝ)^b⁻¹))
  refine ⟨max 5 (max n k),?_⟩
  intro Q hQ
  obtain ⟨a,c⟩ := max_le_iff.mp hQ
  obtain ⟨v,z⟩ := max_le_iff.mp c
  have q : 0 < (Q:ℝ) := by positivity
  have l : (2:ℝ)^b⁻¹ ≤ Real.log Q := by
    have t := Real.log_le_log (Real.exp_pos _) (hk.le.trans (Nat.cast_le.mpr z))
    rwa [Real.log_exp] at t
  have lo : 1 ≤ Real.log Q := (Real.one_le_rpow (by norm_num) (by positivity)).trans l
  have tl : 2 ≤ Real.log Q ^ b := by
    have t := Real.rpow_le_rpow (by positivity) l p.le
    rwa [Real.rpow_inv_rpow (by norm_num) p.ne'] at t
  have low : 4 ≤ Real.log Q ^ (2*b) := by
    rw [mul_comm (2:ℝ),← Nat.cast_two (R:=ℝ),Real.rpow_mul_natCast (by linarith)]
    nlinarith
  have cap : Real.log Q ^ (2*b) ≤ 16*Real.sqrt Q := by
    have t := Real.log_le_rpow_div q.le (by norm_num : (0:ℝ)<1/4)
    have r := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log Q) t 2
    refine (Real.rpow_le_rpow_of_exponent_le lo (by linarith : 2*b ≤ (2:ℝ))).trans ?_
    rw [Real.rpow_two]
    refine r.trans (le_of_eq ?_)
    rw [div_pow,← Real.rpow_mul_natCast q.le,Real.sqrt_eq_rpow]
    norm_num;ring
  have huge := (h Q v).2
  rw [← Real.sqrt_eq_rpow] at huge
  have m : max M 2+1 ≤ (Q:ℝ)/Real.log Q^(2*b) := by
    rw [le_div_iff₀ (by linarith)]
    refine (mul_le_mul_of_nonneg_left cap (by have := le_max_right M 2;linarith)).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right huge (Real.sqrt_nonneg (Q:ℝ)),Real.sq_sqrt q.le]
  have e : max M 2 ≤ (width b Q:ℝ) := by
    unfold width;linarith [Nat.lt_floor_add_one ((Q:ℝ)/Real.log Q^(2*b))]
  have t := (Nat.floor_le (div_nonneg q.le (by linarith : 0 ≤ Real.log Q^(2*b)))).trans
    (div_le_div_of_nonneg_left q.le (by norm_num) low)
  have hi : 4*width b Q ≤ Q := by
    rw [le_div_iff₀ (by norm_num)] at t
    unfold width;exact_mod_cast (show (4:ℝ)*↑⌊(Q:ℝ)/Real.log Q^(2*b)⌋₊ ≤ Q by linarith)
  refine ⟨a,(le_max_left _ _).trans e,?_,by omega,tl⟩
  exact_mod_cast (le_max_right _ _).trans e
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.width_large

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
open Layers
variable {b θ ε : ℝ} {Q d : ℕ}
theorem width_scale (p : 0 < b) (u : b < 1) (a : 5 ≤ Q) (v : 2 ≤ d)
    (w : d=width b Q) (k : d ≤ (Q-1)/2) (l : 2 ≤ Real.log Q ^ b) :
    let n := (d:ℝ)*Q
    let L := Real.log Q
    let N := Real.log n
    (d:ℝ)*L^b ≤ Real.sqrt n ∧ Real.sqrt n ≤ 2*d*L^b ∧
    Real.sqrt n/(2*N^b) ≤ d ∧ (d:ℝ) ≤ 2*Real.sqrt n/N^b ∧
    Real.sqrt n*N^(1-b) ≤ 4*d*L := by
  intro n L N
  have q : 1 < (Q:ℝ) := by exact_mod_cast (by omega : 1 < Q)
  have dp : 1 ≤ (d:ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have lp : 0 < L := Real.log_pos q
  have logs : L ≤ N ∧ N ≤ 2*L := by
    have h := Real.log_le_log (by linarith : 0 < (d:ℝ))
      (by exact_mod_cast (by omega : d ≤ Q) : (d:ℝ) ≤ Q)
    unfold N n L
    rw [Real.log_mul (by positivity) (by positivity)]
    constructor <;> linarith [Real.log_nonneg dp]
  have np := lp.trans_le logs.1
  have e : L^(2*b) = (L^b)^2 := by
    rw [mul_comm (2:ℝ),← Nat.cast_two (R:=ℝ),Real.rpow_mul_natCast lp.le]
  have z : (d:ℝ) ≤ Q/L^(2*b) := by rw [w];exact Nat.floor_le (by positivity)
  have r : (Q:ℝ)/L^(2*b) ≤ 2*d := by
    have j : (Q:ℝ)/L^(2*b) < d+1 := by rw [w];exact Nat.lt_floor_add_one _
    linarith
  rw [le_div_iff₀ (by positivity),e] at z
  rw [div_le_iff₀ (by positivity),e] at r
  have lo : (d:ℝ)*L^b ≤ Real.sqrt n := by
    apply (Real.le_sqrt (by positivity) (by unfold n;positivity)).mpr
    unfold n;linarith only [mul_le_mul_of_nonneg_left z (show (0:ℝ) ≤ d by positivity)]
  have hi : Real.sqrt n ≤ 2*d*L^b := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    unfold n;linarith only [mul_le_mul_of_nonneg_left r (show (0:ℝ) ≤ d by positivity),
      sq_nonneg ((d:ℝ)*L^b)]
  have cap (t : ℝ) (tp : 0 ≤ t) (te : t ≤ 1) : N^t ≤ 2*L^t := by
    refine (Real.rpow_le_rpow np.le logs.2 tp).trans ?_
    rw [Real.mul_rpow (by norm_num) lp.le]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) te).trans (by rw [Real.rpow_one]))
      (by positivity)
  refine ⟨lo,hi,?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith only [hi,mul_le_mul_of_nonneg_left (Real.rpow_le_rpow lp.le logs.1 p.le)
      (show (0:ℝ) ≤ d by positivity)]
  · rw [le_div_iff₀ (by positivity)]
    linarith only [lo,mul_le_mul_of_nonneg_left (cap b p.le u.le) (show (0:ℝ) ≤ d by positivity)]
  refine (mul_le_mul hi (cap (1-b) (by linarith) (by linarith)) (by positivity) (by positivity)).trans ?_
  rw [mul_mul_mul_comm,← Real.rpow_add lp,add_sub_cancel,Real.rpow_one]
  exact le_of_eq (by ring)

theorem density_limit (p : 0 < ε) (a : 2 ≤ d) (k : d ≤ Q)
    (l : 2/ε ≤ d) :
    (1-ε)*((d*Q:ℕ):ℝ) ≤ (↑((d-1)*(Q-1):ℕ):ℝ) := by
  have m : (d:ℝ) ≤ Q := by exact_mod_cast k
  rw [div_le_iff₀ p] at l
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
  nlinarith [mul_le_mul_of_nonneg_right l (Nat.cast_nonneg Q (α:=ℝ))]
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.width_scale
#print axioms Green27.Repair.Robust.density_limit

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
open Layers
variable {b θ ε : ℝ} {Q d : ℕ}
def comparable (n d : ℕ) (b : ℝ) : Prop :=
  Real.sqrt n/(2*Real.log n^b) ≤ d ∧ (d:ℝ) ≤ 2*Real.sqrt n/Real.log n^b

def obstruction (b : ℝ) :=
  ∀ θ ε : ℝ, 0 < θ → 0 < ε → ∃ N : ℕ, ∀ (Q : ℕ) [Fact Q.Prime], N ≤ Q →
  let d := width b Q
  let A := Layers.set (coeff Q d)
  let n := A.card
  5 ≤ Q ∧ 2 ≤ d ∧ d ≤ (Q-1)/2 ∧ n=d*Q ∧
  Additive.differences A d ∧ (∃ v, v ≠ 0 ∧ (Selected.freq A v).card=d) ∧
  comparable n d b ∧ (d:ℝ) ≤ ε*Real.sqrt n ∧
  (∀ x ∈ A, (1-ε)*n ≤ ((A.filter (Additive.repeated A x)).card:ℝ)) ∧
  ∀ S ⊆ A, θ*n ≤ (S.card:ℝ) →
    (θ/8)*Real.sqrt n*(Real.log n)^(1-b) ≤ Real.log ((sumset S n).card:ℝ)

theorem eventual_power (s : 0 < b) (M : ℝ) :
    ∃ N : ℕ, ∀ Q : ℕ, N ≤ Q → M ≤ (Real.log Q)^b := by
  obtain ⟨k,hk⟩ := exists_nat_gt (Real.exp ((max 1 M)^b⁻¹))
  refine ⟨k,fun Q l => ?_⟩
  have t := Real.log_le_log (Real.exp_pos _) (hk.le.trans (Nat.cast_le.mpr l))
  rw [Real.log_exp] at t
  have e := Real.rpow_le_rpow (by positivity) t s.le
  rw [Real.rpow_inv_rpow (by positivity) s.ne'] at e
  exact (le_max_right _ _).trans e

theorem obstruction_proof (p : 0 < b) (u : b < 1) : obstruction b := by
  intro θ ε tp ep
  obtain ⟨k,H⟩ := width_large p u (max (2/ε) (2/θ))
  obtain ⟨j,hj⟩ := eventual_power p (1/ε)
  refine ⟨max k j,?_⟩
  intro Q prime nQ d A n
  obtain ⟨a,c,v,t,w⟩ := H Q ((max_le_iff.mp nQ).1)
  obtain ⟨l,m⟩ := max_le_iff.mp c
  obtain ⟨lo,_,z,y,h⟩ := width_scale p u a v rfl t w
  obtain ⟨sz,ds,att,count,_⟩ := prime_layers a v t
  change A.card = d*Q at sz
  refine ⟨a,v,t,sz,ds,att,?_,?_,?_,?_⟩
  · unfold comparable n;rw [sz,Nat.cast_mul];exact ⟨z,y⟩
  · have e := mul_le_mul_of_nonneg_left (hj Q ((max_le_iff.mp nQ).2)) (Nat.cast_nonneg d (α:=ℝ))
    unfold n;rw [sz,Nat.cast_mul,mul_comm ε,← div_le_iff₀ ep]
    exact le_trans (by rw [div_eq_mul_one_div];exact e) lo
  · intro x hx
    unfold n;rw [count _ hx,sz]
    exact density_limit ep v (by omega) l
  intro S sub dense
  have bnd := log_obstruction (c:=coeff Q d) sub tp dense (by simpa using (show 1 ≤ d by omega))
  rw [Fintype.card_fin,ZMod.card] at bnd
  rw [div_le_iff₀ tp] at m
  have z := Real.log_nonneg (show (1:ℝ) ≤ Q by exact_mod_cast (by omega : 1 ≤ Q))
  unfold n;rw [sz,Nat.cast_mul]
  change Real.sqrt ((d:ℝ)*Q)*Real.log ((d:ℝ)*Q)^(1-b) ≤ 4*d*Real.log Q at h
  change 2 ≤ (d:ℝ)*θ at m
  refine le_trans ?_ bnd
  linarith only [mul_le_mul_of_nonneg_left h tp.le,mul_le_mul_of_nonneg_right m z]
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.obstruction_proof
