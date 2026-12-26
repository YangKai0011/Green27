import Green27.FineRows
import Mathlib.Algebra.Module.CharacterModule

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
namespace Duality
variable {G : Type} [AddCommGroup G]
abbrev RC := AddCircle (1:ℚ)
theorem representative (x : RC) : ∃ q : ℚ, (q : RC) = x :=
  QuotientAddGroup.mk'_surjective _ x
def reprQ (x : RC) := (representative x).choose
def evalQ (x : RC) := circle (reprQ x)
theorem evalQ_coe (x : ℚ) : evalQ x = circle x := by
  have t : (↑(reprQ x) : RC) = ↑x := (representative (x:RC)).choose_spec
  have h : (↑(reprQ x - x) : RC) = 0 := by rw [AddCircle.coe_sub,t,sub_self]
  obtain ⟨j,e⟩ := (AddCircle.coe_eq_zero_iff _).mp h
  rw [zsmul_eq_mul,mul_one] at e
  have f : (reprQ x:ℝ) = x + (j:ℝ) := by exact_mod_cast (by linarith : reprQ x=x+j)
  rw [evalQ,f,circle_add,circle_int,mul_one]

theorem evalQ_zero : evalQ 0 = 1 := by
  simpa only [AddCircle.coe_zero,Rat.cast_zero,circle_zero] using evalQ_coe 0
theorem evalQ_add (x y : RC) : evalQ (x+y) = evalQ x * evalQ y := by
  obtain ⟨a,rfl⟩ := representative x
  obtain ⟨b,rfl⟩ := representative y
  rw [← AddCircle.coe_add,evalQ_coe,evalQ_coe,evalQ_coe,Rat.cast_add,circle_add]

theorem evalQ_ne {x : RC} (hx : x ≠ 0) : evalQ x ≠ 1 := by
  obtain ⟨a,rfl⟩ := representative x
  rw [evalQ_coe,circle]
  intro h
  obtain ⟨n,e⟩ := Complex.exp_eq_one_iff.mp h
  apply hx
  apply (AddCircle.coe_eq_zero_iff _).mpr
  refine ⟨n,?_⟩
  rw [zsmul_eq_mul,mul_one]
  have u : (a:ℂ)=n := by
    apply mul_left_cancel₀ (show (2:ℂ)*Real.pi*Complex.I ≠ 0 by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    push_cast at e
    linear_combination e
  exact_mod_cast u.symm

structure TestChar (G : Type) [AddCommGroup G] where
  val : G → ℂ
  unit : ∀ x, ‖val x‖ = 1
  zero : val 0 = 1
  add : ∀ x y, val (x+y) = val x*val y

theorem TestChar.smul (c : TestChar G) (x : G) (n : ℕ) :
    c.val (n • x) = c.val x ^ n := by
  induction n with
  | zero => simp [c.zero]
  | succ n ih => rw [succ_nsmul,c.add,ih,pow_succ]

theorem separator {a : G} (n : a ≠ 0) :
    ∃ c : TestChar G, ∃ N : ℕ, 0 < N ∧ c.val a ≠ 1 ∧ c.val a ^ N = 1 := by
  obtain ⟨f,ne⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero n
  let F : G →+ RC := f
  let c : TestChar G := ⟨fun x => evalQ (F x),fun x => unit _,
    by rw [map_zero,evalQ_zero],fun x y => by rw [map_add,evalQ_add]⟩
  obtain ⟨q,hq⟩ := representative (F a)
  refine ⟨c,q.den,q.den_pos,evalQ_ne ne,?_⟩
  rw [← c.smul]
  change evalQ (F _) = 1
  rw [map_nsmul,← hq,← AddCircle.coe_nsmul,evalQ_coe,nsmul_eq_mul,Rat.cast_mul,Rat.cast_natCast]
  rw [Rat.cast_def q,mul_div_cancel₀ _ (by exact_mod_cast q.den_pos.ne'),circle_int]

theorem orthogonal (D : Finset G) :
    ∃ (J : Type) (_ : Fintype J), Nonempty J ∧
      ∃ f : J → TestChar G, ∀ x ∈ D, x ≠ 0 → ∑ j, (f j).val x = 0 := by
  induction D using Finset.induction_on with
  | empty =>
    exact ⟨Unit,inferInstance,⟨()⟩,fun _ => ⟨fun _ => 1,fun _ => norm_one,rfl,
      fun _ _ => (one_mul _).symm⟩,by simp⟩
  | @insert a S _ ih =>
    obtain ⟨J,j,h,f,z⟩ := ih
    by_cases p : a = 0
    · refine ⟨J,j,h,f,?_⟩
      intro x hx n
      exact z x ((mem_insert.mp hx).resolve_left (fun e => n (e.trans p))) n
    obtain ⟨c,N,np,ne,t⟩ := separator p
    refine ⟨J × Fin N,inferInstance,⟨h.some,⟨0,np⟩⟩,fun ij =>
      ⟨fun x => (f ij.1).val x * c.val x ^ ij.2.val,
        fun x => by simp [norm_mul,norm_pow,(f ij.1).unit,c.unit],
        by simp [(f ij.1).zero,c.zero],fun x y => by rw [(f ij.1).add,c.add,mul_pow];ring⟩,?_⟩
    intro x hx n
    simp only [Fintype.sum_prod_type,← mul_sum,← sum_mul]
    rcases mem_insert.mp hx with rfl|b
    · have e := geom_sum_mul (c.val x) N
      rw [t,sub_self] at e
      rw [Fin.sum_univ_eq_sum_range (fun i => c.val x ^ i),
        (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr ne),mul_zero]
    rw [z x b n,zero_mul]
end Duality

namespace Duality
variable {G : Type} [AddCommGroup G]
open Geometry
variable {J : Type} [Fintype J]
theorem TestChar.sub (c : TestChar G) (x y : G) : c.val (x-y) = c.val x / c.val y := by
  apply (eq_div_iff (nz (c.unit _))).mpr
  rw [← c.add,sub_add_cancel]

theorem energy (Y : Finset G) (f : J → TestChar G)
    (zero : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ∑ j, (f j).val (x-y) = 0) (c : TestChar G) :
    ∑ j, ‖∑ x ∈ Y, (f j).val x / c.val x‖^2 = (Y.card:ℝ)*Fintype.card J := by
  have expand (j) : (↑(‖∑ x ∈ Y, (f j).val x / c.val x‖^2) : ℂ) =
      ∑ x ∈ Y, ∑ y ∈ Y, (f j).val (x-y)/c.val (x-y) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,sum_mul_sum]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    rw [← Complex.inv_eq_conj (by rw [norm_div,(f j).unit,c.unit,div_one]),
      ← div_eq_mul_inv,(f j).sub,c.sub]
    exact div_div_div_comm _ _ _ _
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [expand]
  rw [sum_comm]
  have diag (x) (hx : x ∈ Y) :
      ∑ j, ∑ y ∈ Y, (f j).val (x-y)/c.val (x-y) = (Fintype.card J:ℂ) := by
    rw [sum_comm,sum_eq_single_of_mem x hx]
    · simp [TestChar.zero]
    intro y hy n
    rw [← sum_div,zero x hx y hy n.symm,zero_div]
  rw [sum_congr rfl diag,sum_const,nsmul_eq_mul]
  push_cast
  rfl

theorem pigeon [Nonempty J] {n : ℕ} (u : J → Fin n) :
    ∃ k : J, Fintype.card J ≤ (univ.filter fun j => u j=u k).card*n := by
  let cap (i) := (univ.filter fun j => u j=i).card
  obtain ⟨k,_,hk⟩ := exists_max_image univ (fun j => cap (u j)) univ_nonempty
  refine ⟨k,?_⟩
  have p := card_le_mul_card_image_of_maps_to (s:=univ) (t:=univ) (f:=u)
    (fun _ _ => mem_univ _) (cap (u k)) (by
      intro b _
      by_cases e : ∃ j, u j=b
      · obtain ⟨j,rfl⟩ := e
        exact hk j (mem_univ _)
      push Not at e
      simp [e])
  simpa only [card_univ,Fintype.card_fin] using p

theorem char_bound (Y : Finset G) {n : ℕ} (label : TestChar G → Fin n)
    (close : ∀ b c, label b = label c → ∀ x ∈ Y, 1/2 ≤ (b.val x / c.val x).re) :
    (Y.card:ℝ) ≤ 4*(n:ℝ) := by
  obtain ⟨I,inst,ne,f,h⟩ := orthogonal ((Y ×ˢ Y).image fun xy => xy.1-xy.2)
  let u i := label (f i)
  obtain ⟨k,b⟩ := pigeon u
  have z (x) (hx : x ∈ Y) (y) (hy : y ∈ Y) (n : x ≠ y) :
      ∑ j, (f j).val (x-y) = 0 :=
    h _ (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩) (sub_ne_zero.mpr n)
  let T := univ.filter fun j => u j=u k
  have low (j) (hj : j ∈ T) :
      ((Y.card:ℝ)/2)^2 ≤ ‖∑ x ∈ Y, (f j).val x/(f k).val x‖^2 := by
    apply pow_le_pow_left₀ (by positivity)
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.re_sum]
    have p := sum_le_sum (s:=Y) (close (f j) (f k) (mem_filter.mp hj).2)
    rw [sum_const,nsmul_eq_mul] at p
    linarith only [p]
  have t := (sum_le_sum low).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ T)
    (fun _ _ _ => sq_nonneg _)).trans (energy Y f z (f k)).le)
  rw [sum_const,nsmul_eq_mul] at t
  have m : (Fintype.card I:ℝ) ≤ T.card*(n:ℝ) := by exact_mod_cast b
  have p : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  by_cases q : Y.card=0
  · rw [q,Nat.cast_zero];positivity
  have y : 0 < (Y.card:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ (mul_pos p y)
  nlinarith only [mul_le_mul_of_nonneg_right m (sq_nonneg (Y.card:ℝ)),
    mul_le_mul_of_nonneg_right t (Nat.cast_nonneg n (α:=ℝ))]
end Duality

end
end Green27.Repair
#print axioms Green27.Repair.Duality.separator
#print axioms Green27.Repair.Duality.orthogonal
#print axioms Green27.Repair.Duality.energy
#print axioms Green27.Repair.Duality.pigeon
#print axioms Green27.Repair.Duality.char_bound
