import Green27.SparseRound
import FiniteSimultaneousApproximation
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Green27.Sparse
open Finset

namespace Field
variable {p : ℕ} [Fact p.Prime]

noncomputable def phase (h x : ZMod p) : ℝ := ((h*x).valMinAbs:ℝ)/p

noncomputable def turn (h : ZMod p) (hn : h ≠ 0) : Turn (ZMod p) where
  f := phase h
  inj := by
    intro a b eq
    unfold phase at eq
    have ep : (p:ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have t := (div_left_inj' ep).mp eq
    have t' : (h*a).valMinAbs=(h*b).valMinAbs := by exact_mod_cast t
    apply mul_left_cancel₀ hn
    simpa using congrArg (fun i : ℤ => (i:ZMod p)) t'
  zero := by simp [phase]
  add := by
    intro x y
    let d := (h*(x+y)).valMinAbs - (h*x).valMinAbs - (h*y).valMinAbs
    have z : (d : ZMod p) = 0 := by
      unfold d
      push_cast
      ring
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp z
    have real := congrArg (Int.cast : ℤ → ℝ) hk
    unfold d at real
    push_cast at real
    refine ⟨k,?_⟩
    unfold phase
    have ep : (p:ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    field_simp
    linarith

theorem bounded (h : ZMod p) (hn : h ≠ 0) : (turn h hn).Bounded := by
  intro x
  change |phase h x| ≤ 1/2
  unfold phase
  have ep : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [abs_div,abs_of_pos ep,div_le_iff₀ ep]
  have hb := ZMod.natAbs_valMinAbs_le (h*x)
  have num : 2*|(h*x).valMinAbs| ≤ (p:ℤ) := by
    rw [← Int.natCast_natAbs]; omega
  have real : 2*|((h*x).valMinAbs:ℝ)| ≤ (p:ℝ) := by exact_mod_cast num
  linarith

def bin (S : Finset (ZMod p)) (d : ℕ) (a : 0 < d) (h : ZMod p) (s : S) : Fin d :=
  ⟨d*(h*s.val).val/p,(Nat.div_lt_iff_lt_mul (Fact.out : p.Prime).pos).mpr
    (Nat.mul_lt_mul_of_pos_left (h*s.val).val_lt a)⟩

theorem same {S : Finset (ZMod p)} {d : ℕ} (hd : 2 ≤ d)
    {x y : ZMod p} (ne : x ≠ y)
    (e : bin S d (by omega) x = bin S d (by omega) y) :
    (turn (x-y) (sub_ne_zero.mpr ne)).Small S (1/d) := by
  intro z hz
  have step := FiniteSimultaneousApproximation.same_bin_difference p d
    (x*z).val (y*z).val (Fact.out : p.Prime).pos (congrArg Fin.val (congrFun e ⟨z,hz⟩))
  let i := ((x*z).val:ℤ)-(y*z).val
  change (d:ℤ)*|i| < p at step
  have norm : ((x-y)*z).valMinAbs=i := by
    apply (ZMod.valMinAbs_spec _ _).mpr
    refine ⟨by unfold i; push_cast; simp [sub_mul],?_⟩
    have bound : 2*|i| < (p:ℤ) := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hd : (2:ℤ) ≤ d) (abs_nonneg _)) step
    rw [Set.mem_Ioc]
    constructor <;> linarith [le_abs_self i,neg_le_abs i]
  change |((((x-y)*z).valMinAbs:ℤ):ℝ)/(p:ℝ)| ≤ 1/(d:ℝ)
  have ep : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have ed : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [norm,abs_div,abs_of_pos ep,div_le_div_iff₀ ep ed,one_mul,mul_comm]
  exact le_of_lt (by exact_mod_cast step : (d:ℝ)*|(i:ℝ)| < (p:ℝ))

end Field
#print axioms Field.same

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Integer words with an l1 height bound, indexed by their allowed marks. -/
def Word (S : Finset G) (h : ℕ) (z : G) :=
  ∃ w : S → ℤ, (∑ i, (w i).natAbs) ≤ h ∧ (∑ i : S, w i • i.val) = z

namespace Turn
variable (t : Turn G)
theorem norm_nsmul (std : t.Bounded) (z : G) (n : ℕ) :
    |t.f (n • z)| ≤ (n:ℝ) * |t.f z| := by
  induction n with
  | zero => simp [t.zero]
  | succ n ih =>
    rw [succ_nsmul,Nat.cast_succ, add_mul,one_mul]
    exact (t.tri std _ _).trans (add_le_add ih le_rfl)

theorem norm_zsmul (std : t.Bounded) (z : G) (n : ℤ) :
    |t.f (n • z)| ≤ (n.natAbs:ℝ) * |t.f z| := by
  rcases n with m|m
  · simpa using t.norm_nsmul std z m
  · have h : Int.negSucc m = -((m+1:ℕ):ℤ) := by omega
    rw [h,neg_smul,natCast_zsmul,Int.natAbs_neg,Int.natAbs_natCast]
    exact (t.neg_le std _).trans (t.norm_nsmul std z (m+1))

theorem word {S : Finset G} {d h : ℕ} {z : G} (std : t.Bounded) (hp : 0 < h)
    (dp : 0 < d) (small : t.Small S (1/(h*d:ℕ))) (e : Word S h z) :
    |t.f z| ≤ 1/(d:ℝ) := by
  obtain ⟨w,cap,rfl⟩ := e
  apply le_trans (t.triangle_sum std _ _)
  refine (sum_le_sum (g:=fun i => ((w i).natAbs:ℝ)*(1/(h*d:ℕ)))
    (fun i _ => (t.norm_zsmul std _ (w i)).trans
      (mul_le_mul_of_nonneg_left (small i i.property) (by positivity)))).trans ?_
  rw [← sum_mul,← Nat.cast_sum]
  refine (mul_le_mul_of_nonneg_right (show ((∑ i, (w i).natAbs:ℕ):ℝ) ≤ h from
    by exact_mod_cast cap) (show (0:ℝ) ≤ 1/(h*d:ℕ) from by positivity)).trans ?_
  push_cast
  exact le_of_eq (by field_simp)
end Turn

def Errors (F S₀ S₁ : Finset G) (h₀ h₁ : ℕ) : Prop :=
  ∀ f ∈ F, ∃ x y, Word S₀ h₀ x ∧ Word S₁ h₁ y ∧ f=x+y

namespace Field
variable {p : ℕ} [Fact p.Prime]

theorem boxes (S T U V : Finset (ZMod p)) {a b c d : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (less : a^S.card*b^T.card*c^U.card*d^V.card < p) :
    ∃ t : Turn (ZMod p), t.Bounded ∧ t.Small S (1/a) ∧ t.Small T (1/b) ∧
         t.Small U (1/c) ∧ t.Small V (1/d) := by
  classical
  let box := fun x : ZMod p => (bin S a (by omega) x,bin T b (by omega) x,
    bin U c (by omega) x,bin V d (by omega) x)
  obtain ⟨x,y,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt box
    (by simpa [Fintype.card_fun,ZMod.card,mul_assoc] using less)
  simp only [box,Prod.mk.injEq] at e
  exact ⟨_,bounded _ (sub_ne_zero.mpr ne),same ha ne e.1,same hb ne e.2.1,
    same hc ne e.2.2.1,same hd ne e.2.2.2⟩

theorem price (S T U V : Finset (ZMod p)) {a b c d : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (less : S.card*Real.log a+T.card*Real.log b+U.card*Real.log c+V.card*Real.log d <
      Real.log p) :
    ∃ t : Turn (ZMod p), t.Bounded ∧ t.Small S (1/a) ∧ t.Small T (1/b) ∧
         t.Small U (1/c) ∧ t.Small V (1/d) := by
  apply boxes S T U V ha hb hc hd
  by_contra! rev
  have ep : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h := Real.log_le_log ep (show (p:ℝ) ≤ ((a^S.card*b^T.card*c^U.card*d^V.card:ℕ):ℝ)
    from by exact_mod_cast rev)
  push_cast at h
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at h
  simp only [Real.log_pow] at h
  exact less.not_ge h
end Field

#print axioms Turn.word
#print axioms Field.price

namespace Field
variable {p : ℕ} [Fact p.Prime]

def Rsize (c k r : ℕ) := 12*c*((Raw.degree k r)^4+1)+1

noncomputable def budget (n c s₀ s₁ h₀ h₁ q m h d : ℕ) : ℝ :=
  s₀*Real.log (h₀*d:ℕ)+s₁*Real.log (h₁*d:ℕ)+
  (9*(c:ℝ)/q + h*(5*(m:ℝ))+8)*Real.log d + 4*Real.sqrt n * Real.log 128

/-- The exact, finite, uniform three-list test after the alphabet reduction. -/
theorem tests {C F S₀ S₁ S H M : Finset (ZMod p)} {n h₀ h₁ q m h d k : ℕ}
    (errors : Errors F S₀ S₁ h₀ h₁) (p₀ : 0 < h₀) (p₁ : 0 < h₁)
    (qp : 0 < q) (dp : 2 ≤ d)
    (cost : q*S.card ≤ 9*C.card) (hh : H.card^2 ≤ 16*n)
    (hm : M.card ≤ h*(5*m)+8)
    (less : budget n C.card S₀.card S₁.card h₀ h₁ q m h d < Real.log p) :
    let τ := Raw.height k * (2/(d:ℝ))
    ∃ t : Turn (ZMod p), t.Bounded ∧
      t.Small (scaled (F ∪ S) (Raw.height k)) τ ∧ t.Small H (1/128) ∧ t.Small M τ := by
  have bound : ((S ∪ M).card:ℝ) ≤ 9*(C.card:ℝ)/q + h*(5*(m:ℝ))+8 := by
    have qpos : (0:ℝ)<q := by exact_mod_cast qp
    have a : (S.card:ℝ) ≤ 9*(C.card:ℝ)/q :=
      (le_div_iff₀ qpos).mpr (by rw [mul_comm]; exact_mod_cast cost)
    have b : (M.card:ℝ) ≤ h*(5*(m:ℝ))+8 := by exact_mod_cast hm
    have c : ((S ∪ M).card:ℝ) ≤ (S.card:ℝ)+M.card := by exact_mod_cast card_union_le S M
    linarith
  have dh : (H.card:ℝ) ≤ 4*Real.sqrt n := by
    have b : (H.card:ℝ)^2 ≤ 16*n := by exact_mod_cast hh
    have s := Real.sqrt_le_sqrt b
    rw [Real.sqrt_sq (Nat.cast_nonneg _),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 16),
      show Real.sqrt 16 = 4 by norm_num] at s
    exact s
  have dd : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have dd' : 0 < (d:ℝ) := by linarith
  have y : 0 < (2:ℝ)/d := by positivity
  have z : 1/(d:ℝ) ≤ 2/d := by gcongr; norm_num
  obtain ⟨t,std,t₀,t₁,u,v⟩ := price S₀ S₁ (S ∪ M) H
    (show 2 ≤ h₀*d by nlinarith) (show 2 ≤ h₁*d by nlinarith) dp (show 2 ≤ 128 by norm_num)
    (lt_of_le_of_lt (add_le_add
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right bound (Real.log_nonneg dd)))
      (mul_le_mul_of_nonneg_right dh (Real.log_nonneg (by norm_num)))) less)
  have fine : t.Small (F ∪ S) (2/(d:ℝ)) := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨a,b,a0,b0,rfl⟩ := errors _ hx
      have smalla := t.word std p₀ (by omega : 0 < d) t₀ a0
      have smallb := t.word std p₁ (by omega : 0 < d) t₁ b0
      apply (t.tri std _ _).trans
      exact (add_le_add smalla smallb).trans_eq (by ring)
    exact (u _ (mem_union_left _ hx)).trans z
  refine ⟨t,std,fun x hx => in_scaled.mp hx t std _ y.le fine,by norm_num at v; exact v,?_⟩
  intro x hx
  have ph : 1 ≤ Raw.height k := by
    unfold Raw.height
    exact le_add_of_le_of_nonneg (by norm_num) (by positivity)
  exact ((u _ (mem_union_right _ hx)).trans z).trans (le_mul_of_one_le_left y.le ph)

theorem alphabet_finite {A C F S₀ S₁ : Finset (ZMod p)}
    (nus : NoUniqueSums A) (rep : ∀ x ∈ A, ∃ u ∈ C, ∃ v ∈ C, x-(u+v) ∈ F)
    {h₀ h₁ k q r h m d : ℕ}
    (errors : Errors F S₀ S₁ h₀ h₁) (p₀ : 0 < h₀) (p₁ : 0 < h₁)
    (kq : q ≤ k) (pos : 0 < q) (rp : 1 ≤ r)
    (room : (Petal.complexity C.card:ℝ)*q < Real.exp ((r:ℝ)/(q:ℝ)^8))
    (dp : 2 ≤ d) (cap : Rsize C.card k r + 1 ≤ m^2)
    (shrink : Rsize C.card k r * 23^h < 8*24^h)
    (rad : 103*(Raw.height k * (2/(d:ℝ)))*8^h < 1/32) :
    Real.log p ≤ budget A.card C.card S₀.card S₁.card h₀ h₁ q m h d := by
  by_contra! bad
  let τ := Raw.height k * (2/(d:ℝ))
  have ht : 0 ≤ τ := by unfold τ Raw.height; positivity
  have he : τ ≤ 1/128 := by
    have e : (1:ℝ) ≤ 8^h := one_le_pow₀ (by norm_num)
    change 103*τ*8^h < _ at rad
    nlinarith
  obtain ⟨S,cost,out⟩ := two_summand_reduce A C F nus rep kq pos rp room ht he (by norm_num)
  have test := fun (H M : Finset (ZMod p)) (hh : H.card^2 ≤ 16*A.card) (hm : M.card ≤ h*(5*m)+8) =>
    tests (k:=k) errors p₀ p₁ pos dp cost hh hm bad
  rcases out with none|⟨H,R,hh,hr,cov⟩
  · obtain ⟨t,_,sm,_,_⟩ := test ∅ ∅ (by simp) (by simp)
    exact none ⟨t,sm⟩
  have mp : 0 < m := by
    by_contra! h0
    rw [show m=0 by omega] at cap
    simp at cap
  exact tail_finish nus ht (by norm_num) cov h m mp ((Nat.add_le_add_right hr _).trans cap)
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ hr) shrink) rad (fun M => test H M hh)

end Field
#print axioms Field.alphabet_finite

end Green27.Sparse
