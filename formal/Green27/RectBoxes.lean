import Green27.RectPacking

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
open Green27.Sparse.Field
variable {p n : ℕ} [Fact p.Prime] {K κ : ℝ}
def width (n : ℕ) (κ : ℝ) := ⌈16*(n:ℝ)^(κ+1)⌉₊
def fee (K κ : ℝ) := 2*K*(K+16+(κ+1+K)/xi)
theorem fee_pos (kp : 0 < K) (t : 0 < κ) : 0 < fee K κ := by
  unfold fee xi;positivity

theorem width_ok (np : 1 ≤ n) (t : 0 < κ) :
    2 ≤ width n κ ∧ 16*(n:ℝ)^(κ+1) ≤ width n κ ∧
      Real.log (width n κ) ≤ 16+(κ+1)*Real.log n := by
  have nl : (1:ℝ) ≤ n := by exact_mod_cast np
  have h := Real.one_le_rpow nl (by linarith : 0 ≤ κ+1)
  have s : 2 ≤ width n κ := by
    have w := Nat.le_ceil (16*(n:ℝ)^(κ+1))
    unfold width;exact_mod_cast (by linarith : (2:ℝ) ≤ ↑⌈16*(n:ℝ)^(κ+1)⌉₊)
  refine ⟨s,Nat.le_ceil _,?_⟩
  have u := Nat.ceil_lt_add_one (show 0 ≤ 16*(n:ℝ)^(κ+1) by positivity)
  have b : (width n κ:ℝ) ≤ 17*(n:ℝ)^(κ+1) := by unfold width;linarith
  have l := Real.log_le_log (by positivity) b
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_rpow (by positivity)] at l
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<17)]

theorem price_one (np : 1 ≤ n) {s h : ℕ} (hp : 0 < h)
    (kp : 0 < K) (t : 0 < κ) {u : ℝ} (lo : xi ≤ u)
    (cnt : (s:ℝ) ≤ K*(n:ℝ)^(1/2-u)) (ht : Real.log h ≤ K*(n:ℝ)^u+K*Real.log n) :
    s*Real.log (↑(h*width n κ:ℕ):ℝ) ≤ K*(K+16+(κ+1+K)/xi)*Real.sqrt n := by
  obtain ⟨l,_,z⟩ := width_ok np t
  have nl : (1:ℝ) ≤ n := by exact_mod_cast np
  have x : 0 < xi := by norm_num [xi]
  have y := Real.one_le_rpow nl (x.le.trans lo)
  have ln : Real.log n ≤ (n:ℝ)^u/xi := (Real.log_le_rpow_div (Nat.cast_nonneg _) x).trans
    (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le nl lo) x.le)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  have b : Real.log h+Real.log (width n κ) ≤ (K+16+(κ+1+K)/xi)*(n:ℝ)^u := by
    have a := mul_le_mul_of_nonneg_left ln (show 0 ≤ κ+1+K by positivity)
    rw [← mul_div_assoc,mul_comm _ ((n:ℝ)^u),mul_div_assoc] at a
    linarith only [ht,z,y,a]
  have non : 0 ≤ Real.log h+Real.log (width n κ) := add_nonneg
    (Real.log_nonneg (by exact_mod_cast hp)) (Real.log_nonneg (by exact_mod_cast
      (by omega : 1 ≤ width n κ)))
  refine (mul_le_mul cnt b non (by positivity)).trans ?_
  rw [mul_mul_mul_comm,← Real.rpow_add (by positivity),sub_add_cancel,Real.sqrt_eq_rpow]

structure Marks (p : ℕ) [Fact p.Prime] where
  S : Finset (ZMod p)
  U : Finset (ZMod p)
  h : ℕ
  k : ℕ
namespace Marks
variable (L : Marks p)
def allowed (n : ℕ) (K : ℝ) := FineBounds n L.S.card L.U.card L.h L.k K
def contains (f : ZMod p) := ∃ a b, Word L.S L.h a ∧ Word L.U L.k b ∧ f=a+b
def A (n : ℕ) (κ : ℝ) := max L.h 1*width n κ
def B (n : ℕ) (κ : ℝ) := max L.k 1*width n κ
theorem price (m : 2 ≤ n) (kp : 0 < K) (t : 0 < κ) (h : L.allowed n K) :
    let I := (L.S → Fin (L.A n κ)) × (L.U → Fin (L.B n κ))
    Real.log (Fintype.card I) ≤ fee (max K 1) κ * Real.sqrt n := by
  have w := (width_ok (show 1 ≤ n by omega) t).1
  have d := standard_bounds kp m h
  have f := d.pos₀
  have g := d.pos₁
  have nl : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have a := price_one (by omega : 1 ≤ n) f (show 0 < max K 1 by positivity)
    t (s:=L.S.card) (u:=alpha-beta) (by norm_num [alpha,beta,xi]) (by
      rw [show (1/2:ℝ)-(alpha-beta)=1/2-alpha+beta by ring]
      exact d.marks₀)
    (by
      have e := Real.rpow_le_rpow_of_exponent_le nl
        (by norm_num [beta,alpha] : beta ≤ alpha-beta)
      exact (d.log₀.trans (mul_le_mul_of_nonneg_left e (by positivity))).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) (Real.log_nonneg nl))))
  have b := price_one (by omega : 1 ≤ n) g (show 0 < max K 1 by positivity)
    t le_rfl d.marks₁ (d.log₁.trans (le_add_of_nonneg_left (by positivity)))
  dsimp only
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,
    Fintype.card_fin,Fintype.card_fin,A,B]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast at a b
  unfold fee
  linarith only [a,b]
end Marks
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.width_ok
#print axioms Green27.Repair.Rectangle.Marks.price

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
open Green27.Sparse.Field
variable {p n : ℕ} [Fact p.Prime] {K κ : ℝ}
theorem boxes (L : Marks p) (m : 2 ≤ n) (kp : 0 < K) (t : 0 < κ)
    (h : L.allowed n K) :
    ∃ (I : Type) (_ : Fintype I) (f : ZMod p → I),
      Real.log (Fintype.card I) ≤ fee (max K 1) κ * Real.sqrt n ∧
      ∀ x y, f x=f y → ∀ z, L.contains z → |phase (x-y) z| ≤ 2/(width n κ:ℝ) := by
  have v := (width_ok (by omega : 1 ≤ n) t).1
  have a : 2 ≤ L.A n κ := v.trans (le_mul_of_one_le_left (Nat.zero_le _) (le_max_right _ _))
  have b : 2 ≤ L.B n κ := v.trans (le_mul_of_one_le_left (Nat.zero_le _) (le_max_right _ _))
  let f (x : ZMod p) := (bin L.S (L.A n κ) (by omega) x, bin L.U (L.B n κ) (by omega) x)
  refine ⟨_,inferInstance,f,L.price m kp t h,?_⟩
  intro x y e z r
  by_cases q : x=y
  · simp [q,phase];positivity
  obtain ⟨i,j,hi,hj,rfl⟩ := r
  have k := bounded _ (sub_ne_zero.mpr q)
  have s := (turn _ (sub_ne_zero.mpr q)).word k (show 0 < max L.h 1 by omega)
    (show 0 < width n κ by omega) (Field.same a q (congrArg Prod.fst e)) (hi.raise (le_max_left _ _))
  have u := (turn _ (sub_ne_zero.mpr q)).word k (show 0 < max L.k 1 by omega)
    (show 0 < width n κ by omega) (Field.same b q (congrArg Prod.snd e)) (hj.raise (le_max_left _ _))
  exact ((turn _ _).tri k i j).trans ((add_le_add s u).trans (le_of_eq (by ring)))

theorem width_small (m : 2 ≤ n) (t : 0 < κ) :
    2/(width n κ:ℝ) ≤ (n:ℝ)^(-κ) ∧ 8*(2/(width n κ:ℝ)) ≤ 1/(n:ℝ) := by
  have np : 0 < (n:ℝ) := by positivity
  have l : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨h,k,_⟩ := width_ok (by omega : 1 ≤ n) t
  rw [Real.rpow_add_one np.ne'] at k
  rw [Real.rpow_neg np.le,← one_div,← mul_div_assoc]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left l (show 0 ≤ (n:ℝ)^κ by positivity)]
  rw [div_le_div_iff₀ (by positivity) np]
  nlinarith [Real.one_le_rpow l t.le]

theorem largest {I : Type} [Fintype I] (f : ZMod p → I) :
    ∃ b : ZMod p, (p:ℝ) ≤ ((univ.filter fun x => f x=f b).card:ℝ)*Fintype.card I := by
  obtain ⟨b,h⟩ := Duality.pigeon (fun x => Fintype.equivFin I (f x))
  simp only [ZMod.card,EmbeddingLike.apply_eq_iff_eq] at h
  exact ⟨b,by exact_mod_cast h⟩
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.boxes
#print axioms Green27.Repair.Rectangle.width_small
#print axioms Green27.Repair.Rectangle.largest
