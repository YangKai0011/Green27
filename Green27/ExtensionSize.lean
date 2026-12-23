import Green27.ExtensionRound

namespace Green27.Sparse
open Finset

namespace Extend
noncomputable section
open Field
variable {n : ℕ}

def steps (n : ℕ) : ℕ := ⌈25 * Real.log (n:ℝ)⌉₊
def R (n : ℕ) : ℕ := up n (1/2 - beta/4)
def Q₁ (n : ℕ) : ℕ := up n (1/2 - beta/2)
def Q₂ (n : ℕ) : ℕ := up n 0.001

theorem step_size (s : Scale n) :
    n*23^(steps n) < 24^(steps n) ∧
    (steps n:ℝ) ≤ 27*Real.log n ∧ Cost n (steps n) (3*gap) := by
  have vp : (1:ℝ)/2 ≤ Real.log n := by
    have k := Real.log_le_sub_one_of_pos (inv_pos.mpr (by norm_num : (0:ℝ)<2))
    rw [Real.log_inv] at k
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast s.big : (2:ℝ) ≤ n)]
  have low : 25*Real.log n ≤ (steps n:ℝ) := Nat.le_ceil _
  have hi : (steps n:ℝ) < 25*Real.log n+1 := Nat.ceil_lt_add_one (by linarith)
  have bound : (steps n:ℝ) ≤ 27*Real.log n := by linarith
  refine ⟨geom_round (by have := s.big;omega) (by linarith),bound,Nat.cast_nonneg _,?_⟩
  exact bound.trans (((s.const (by norm_num : (0:ℝ)≤27) (by norm_num)).prod s.log_cost s).up
      s (by norm_num [gap])).2

theorem room_gen (s : Scale n) {m q r b : ℕ} (mp : (m:ℝ) ≤ (n:ℝ))
    (qp : 0 < q) {a d : ℝ} (qsmall : Cost n q a) (aq : a ≤ 1)
    (rlarge : (n:ℝ)^d ≤ r) (gap' : (gap+2*gap)+a*b < d) :
    (m:ℝ)*q < Real.exp ((r:ℝ)/(q:ℝ)^b) := by
  have np := s.pos
  have u : (q:ℝ) ≤ n := by simpa using (qsmall.up s aq).2
  refine lt_of_le_of_lt (mul_le_mul mp u (Nat.cast_nonneg _) np.le) ?_
  apply (Real.log_lt_iff_lt_exp (by positivity : (0:ℝ)< (n:ℝ)*n)).mp
  rw [Real.log_mul np.ne' np.ne',← two_mul,lt_div_iff₀ (by positivity : (0:ℝ)<(q:ℝ)^b)]
  have c := (s.const (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).prod s.log_cost s
  exact lt_of_le_of_lt (c.prod (qsmall.times b s) s).2
    (lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt s.lt gap') rlarge)

theorem for_rounds {m c : ℕ} (s : Scale n) (sm : (m:ℝ) ≤ (n:ℝ)^(1-beta))
    (sc : (c:ℝ) ≤ (n:ℝ)^(0.50002:ℝ)) :
    Mixed.Budget m m (c+1) (R n) (Q₁ n) (Q₂ n) ∧
    m*23^(steps n) < 8*24^(steps n) ∧
    ((c+1:ℕ):ℝ)+8 ≤ (n:ℝ)^alphabetExp ∧
    ((steps n * (17*R n):ℕ):ℝ) ≤ (n:ℝ)^(1/2-xi) := by
  have mp : (m:ℝ) ≤ (n:ℝ) := by
    have b := Real.rpow_le_rpow_of_exponent_le s.lt.le (show (1:ℝ)-beta ≤ 1 by norm_num [beta])
    rw [Real.rpow_one] at b
    exact sm.trans b
  obtain ⟨a,b,e⟩ := s.round (a:=1/2-beta/4) (by norm_num [beta])
  obtain ⟨x,y,l⟩ := s.round (a:=1/2-beta/2) (by norm_num [beta])
  obtain ⟨z,w,j⟩ := s.round (a:=0.001) (by norm_num)
  have cr : Cost n c 0.50002 := ⟨Nat.cast_nonneg _,sc⟩
  have cp := cr.sum (s.const (by norm_num : (0:ℝ)≤1) (by norm_num))
    s (d:=0.50003) (by norm_num [gap]) (by norm_num [gap])
  refine ⟨⟨a,x,z,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · have f := sm.trans (Real.rpow_le_rpow_of_exponent_le s.lt.le
      (show (1:ℝ)-beta ≤ (1/2-beta/2)+(1/2-beta/4) by norm_num [beta]))
    rw [Real.rpow_add s.pos] at f
    exact_mod_cast f.trans (mul_le_mul y b (Real.rpow_nonneg s.pos.le _)
      (Nat.cast_nonneg _))
  · have f := (cp.up s (show (0.50003:ℝ) ≤ 0.001+(1/2-beta/4) by norm_num [beta])).2
    rw [Real.rpow_add s.pos] at f
    exact_mod_cast f.trans (mul_le_mul w b (Real.rpow_nonneg s.pos.le _) (Nat.cast_nonneg _))
  · exact room_gen s mp x l (by norm_num [gap,beta]) b (by norm_num [gap,beta])
  · exact room_gen s mp z j (by norm_num [gap]) b (by norm_num [gap,beta])
  · have le : m ≤ n := by exact_mod_cast mp
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ le)
      ((step_size s).1.trans_le (Nat.le_mul_of_pos_left _ (by norm_num)))
  · push_cast
    exact (cp.sum (s.const (by norm_num : (0:ℝ)≤8) (by norm_num)) s
      (d:=alphabetExp) (by norm_num [alphabetExp,gap]) (by norm_num [alphabetExp,gap])).2
  · push_cast
    have k := s.const (by norm_num : (0:ℝ)≤17) (by norm_num)
    exact (((step_size s).2.2.prod (k.prod e s) s).up s (by norm_num [xi,beta,gap])).2

end
end Extend
#print axioms Extend.for_rounds

namespace Extend
open Field
variable {p : ℕ} [Fact p.Prime]
variable {n : ℕ} {F : Frame (ZMod p)} {K : ℝ}

theorem height_bound {h r : ℕ} (s : Scale n) (hp : 0 < h) (rp : 0 < r)
    (le : r ≤ 8^(steps n)) :
    Real.log ((h*r:ℕ):ℝ) ≤ Real.log h + 189*Real.log n := by
  have u := Real.log_le_log (by exact_mod_cast rp : (0:ℝ) < r)
    (show (r:ℝ) ≤ (8:ℝ)^(steps n) by exact_mod_cast le)
  rw [Real.log_pow] at u
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  have a : Real.log 8 ≤ 7 := (Real.log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < 8)).trans (by norm_num)
  linarith only [u,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (steps n) :
     (0:ℝ) ≤ _),(step_size s).2.1]

theorem enlarge {M : Finset (ZMod p)} {r : ℕ} (s : Scale n)
    (b : Allowance n F.B.card F.S.card F.b F.s K) (rp : 0 < r) (le : r ≤ 8^(steps n))
    (mc : M.card ≤ steps n * (17*R n)) :
    Allowance n F.B.card (F.S ∪ M).card (F.b*r) (F.s*r) (K+200) := by
  have rb : Cost n (R n) (1/2-beta/4+gap) :=
    (s.round (a:=1/2-beta/4) (by norm_num [beta])).2.2
  have k := s.const (by norm_num : (0:ℝ) ≤ 17) (by norm_num)
  have extra : (M.card:ℝ) ≤ (n:ℝ)^(1/2-xi) := by
    have p : (M.card:ℝ) ≤ (steps n:ℝ)*(17*R n) := by exact_mod_cast mc
    exact p.trans (((step_size s).2.2.prod (k.prod rb s) s).up s (by norm_num [xi,beta,gap])).2
  have hc : ((F.S ∪ M).card:ℝ) ≤ (F.S.card:ℝ)+M.card := by
    exact_mod_cast card_union_le F.S M
  have l := (s.log_cost.up s (show 2*gap ≤ beta by norm_num [beta,gap])).2
  refine ⟨by linarith [b.one],Nat.mul_pos b.pos₀ rp,Nat.mul_pos b.pos₁ rp,?_,?_,?_,?_⟩
  · exact b.marks₀.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg s.pos.le _))
  · linarith only [b.marks₁,hc,extra,Nat.cast_nonneg M.card (α:=ℝ)]
  · linarith only [height_bound s b.pos₀ rp le,b.log₀,l,s.log_cost.1]
  · linarith only [height_bound s b.pos₁ rp le,b.log₁,s.log_cost.1]

theorem order {M : Finset (ZMod p)} {r : ℕ} (s : Scale n)
    (hk : K+200 ≤ (n:ℝ)^gap) (b : Allowance n F.B.card F.S.card F.b F.s K)
    (rp : 0 < r) (le : r ≤ 8^(steps n))
    (mc : M.card ≤ steps n * (17*R n))
    (large : (3+4*Real.log 128)*Real.sqrt n < Real.log p) : F.Orders M r := by
  classical
  let U := univ.filter (F.Cheap M r)
  have b' := enlarge s b rp le mc
  have err : Errors U F.B (F.S ∪ M) (F.b*r) (F.s*r) := fun z hz => (mem_filter.mp hz).2
  have cl : Cost n (0:ℕ) alphabetExp :=
    by simp [Cost,Real.rpow_nonneg s.pos.le]
  obtain ⟨t,_,small,_,_⟩ := Field.tests (C:=∅) (k:=Q n) err b'.pos₀ b'.pos₁
    (qbound s).1 (bins_pos s) (S:=∅) (by simp) (H:=∅) (by simp)
    (M:=∅) (by simp) ((gain s hk b' cl).trans_lt large)
  refine ⟨t,?_⟩
  intro x hx
  have one : 1 ≤ Raw.height (Q n) := by
    unfold Raw.height
    exact le_add_of_le_of_nonneg (by norm_num) (by positivity)
  have inside : x ∈ scaled (U ∪ ∅) (Raw.height (Q n)) := by
    apply in_scaled.mpr
    intro t _ δ hd test
    have a : x ∈ U := mem_filter.mpr ⟨mem_univ _,hx⟩
    exact (test _ (mem_union_left _ a)).trans (le_mul_of_one_le_left hd one)
  have w := small x inside
  have rad := rad_bound s
  have pow : (1:ℝ) ≤ 8^(rounds n) := one_le_pow₀ (by norm_num)
  nlinarith only [abs_nonneg (t.f x),w,pow,rad]

end Extend
#print axioms Extend.order

end Green27.Sparse
