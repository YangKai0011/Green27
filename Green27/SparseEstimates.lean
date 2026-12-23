import Green27.SparseScale
import Green27.SparseTurn

namespace Green27.Sparse
noncomputable section
namespace Field
variable {n : ℕ}

/-- The two height budgets in (2.2), with a common uniform constant K.
The second logarithmic height is at most K * log n. -/
structure Allowance (n s₀ s₁ h₀ h₁ : ℕ) (K : ℝ) : Prop where
  one : 1 ≤ K
  pos₀ : 0 < h₀
  pos₁ : 0 < h₁
  marks₀ : (s₀:ℝ) ≤ K*(n:ℝ)^(1/2-alpha+beta)
  marks₁ : (s₁:ℝ) ≤ K*(n:ℝ)^(1/2-xi)
  log₀ : Real.log h₀ ≤ K*(n:ℝ)^beta
  log₁ : Real.log h₁ ≤ K*Real.log n

def Q (n : ℕ) := up n 0.0003
def P (n : ℕ) := up n 0.003
def M (n : ℕ) := up n 0.35
def alphabetExp : ℝ := 0.5001

theorem qbound (s : Scale n) :
    0 < Q n ∧ (n:ℝ)^(0.0003:ℝ) ≤ Q n ∧ Cost n (Q n) 0.00031 := by
  obtain ⟨a,b,c⟩ := s.round (a:=0.0003) (by norm_num)
  exact ⟨a,b,c.up s (by norm_num [gap])⟩

theorem pbound (s : Scale n) :
    0 < P n ∧ (n:ℝ)^(0.003:ℝ) ≤ P n ∧ Cost n (P n) 0.00301 := by
  obtain ⟨a,b,c⟩ := s.round (a:=0.003) (by norm_num)
  exact ⟨a,b,c.up s (by norm_num [gap])⟩

theorem mbound (s : Scale n) :
    0 < M n ∧ (n:ℝ)^(0.35:ℝ) ≤ M n ∧ Cost n (M n) 0.36 := by
  obtain ⟨a,b,c⟩ := s.round (a:=0.35) (by norm_num)
  exact ⟨a,b,c.up s (by norm_num [gap])⟩

theorem raw_cost (s : Scale n) :
    Cost n (Raw.height (Q n)) 0.001 ∧
    Cost n (Raw.degree (Q n) (P n)) 0.023 := by
  have q := (qbound s).2.2
  have r := (pbound s).2.2
  have one := s.const (by norm_num : (0:ℝ) ≤ 1) (by norm_num)
  have two := s.const (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have eight := s.const (by norm_num : (0:ℝ) ≤ 8) (by norm_num)
  have large := s.const (by norm_num : (0:ℝ) ≤ 4*10^8) (by norm_num)
  have a := (two.prod q s).sum one s (d:=0.00032) (by norm_num [gap]) (by norm_num [gap])
  constructor
  · exact large.sum (eight.prod (a.prod large s) s) s (by norm_num [gap]) (by norm_num [gap])
  have c₁ := s.const (by norm_num : (0:ℝ) ≤ 64) (by norm_num)
  have c₂ := s.const (by norm_num : (0:ℝ) ≤ 256) (by norm_num)
  have d := c₂.prod (eight.prod (eight.prod ((c₁.prod r s).times 7 s) s) s) s
  have e := one.sum (eight.prod d s) s (d:=0.022) (by norm_num [gap]) (by norm_num [gap])
  unfold Raw.degree Petal.dstep
  push_cast
  exact (q.prod e s).up s (b:=0.023) (by norm_num)

theorem size_cost {l : ℕ} (s : Scale n) (cl : Cost n l alphabetExp) :
    Cost n ((Rsize l (Q n) (P n):ℝ)+1) 0.60 := by
  have one := s.const (by norm_num : (0:ℝ) ≤ 1) (by norm_num)
  have a := s.const (by norm_num : (0:ℝ) ≤ 12) (by norm_num)
  have b := ((raw_cost s).2.times 4 s).sum one s (d:=0.093)
    (by norm_num [gap]) (by norm_num [gap])
  have c := (((a.prod cl s).prod b s).sum one s (d:=0.595)
    (by norm_num [alphabetExp,gap]) (by norm_num [gap]))
  unfold Rsize
  push_cast
  exact c.sum one s (by norm_num [gap]) (by norm_num [gap])

theorem cap_size {l : ℕ} (s : Scale n) (cl : Cost n l alphabetExp) :
    Rsize l (Q n) (P n)+1 ≤ (M n)^2 ∧
      Rsize l (Q n) (P n)*23^(rounds n) < 8*24^(rounds n) := by
  have real := size_cost s cl
  have a := real.up s (show (0.60:ℝ) ≤ 0.35*(2:ℕ) by norm_num)
  have e := a.2
  rw [Real.rpow_mul_natCast s.pos.le] at e
  have bound := e.trans (pow_le_pow_left₀ (Real.rpow_nonneg s.pos.le _) (mbound s).2.1 2)
  have b := (real.up s (show (0.60:ℝ) ≤ 1 by norm_num)).2
  rw [Real.rpow_one] at b
  have b' : Rsize l (Q n) (P n)+1 ≤ n := by exact_mod_cast b
  constructor
  · exact_mod_cast bound
  have lt := Nat.mul_le_mul_right (23^(rounds n))
    (show Rsize l (Q n) (P n) ≤ n by omega)
  exact lt_of_le_of_lt lt ((round_drop s).trans_le (Nat.le_mul_of_pos_left _ (by norm_num)))

theorem sample_room {l : ℕ} (s : Scale n) (cl : Cost n l alphabetExp) :
    (Petal.complexity l:ℝ) * Q n < Real.exp ((P n:ℝ)/(Q n:ℝ)^8) := by
  have cp := s.const (by norm_num : (0:ℝ) ≤ 256) (by norm_num)
  have upper : (Petal.complexity l:ℝ) * Q n ≤ (n:ℝ)^6 := by
    have c := ((cp.prod (cp.prod (cl.times 8 s) s) s).prod (qbound s).2.2 s).up s
      (b:=6) (by norm_num [gap,alphabetExp])
    unfold Petal.complexity
    push_cast
    simpa using c.2
  have np := s.pos
  apply lt_of_le_of_lt upper
  apply (Real.log_lt_iff_lt_exp (by positivity : (0:ℝ) < (n:ℝ)^6)).mp
  have qp := (qbound s).1
  apply (lt_div_iff₀ (by positivity : (0:ℝ) < (Q n:ℝ)^8)).mpr
  rw [Real.log_pow]
  have six := s.const (by norm_num : (0:ℝ) ≤ (6:ℕ)) (by norm_num)
  have u := (six.prod s.log_cost s).prod ((qbound s).2.2.times 8 s) s
  exact lt_of_le_of_lt u.2 (lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt s.lt
    (by norm_num [gap])) (pbound s).2.1)

def bins (n : ℕ) := (10000*n)*8^(rounds n)

theorem bins_pos (s : Scale n) : 2 ≤ bins n :=
  le_trans (show 2 ≤ 10000*n by have := s.big; omega)
    (Nat.le_mul_of_pos_right _ (by positivity))

theorem rad_bound (s : Scale n) :
    103*(Raw.height (Q n) * (2/(bins n:ℝ)))*8^(rounds n) < (1:ℝ)/32 := by
  have np := s.pos
  have le := ((raw_cost s).1.up s (show (0.001:ℝ) ≤ 1 by norm_num)).2
  rw [Real.rpow_one] at le
  have hl : 32 * 103 * Raw.height (Q n) * 2 < 10000*(n:ℝ) := by linarith
  unfold bins
  push_cast
  have hb : (0:ℝ)<8^(rounds n) := by positivity
  field_simp
  linarith

theorem log_d_cost (s : Scale n) :
    Cost n (Real.log (bins n:ℝ)) (7*gap) := by
  have np := s.pos
  unfold bins
  push_cast
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow]
  have cb : Cost n (Real.log 10000) gap :=
    s.const (Real.log_nonneg (by norm_num))
      ((Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10000)).trans (by norm_num))
  have ce : Cost n (Real.log 8) gap :=
    s.const (Real.log_nonneg (by norm_num))
      ((Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)).trans (by norm_num))
  have top := cb.sum s.log_cost s (d:=3*gap) (by norm_num [gap]) (by norm_num [gap])
  exact top.sum ((rounds_cost s).prod ce s) s (by norm_num [gap]) (by norm_num [gap])

theorem gain {s₀ s₁ h₀ h₁ l : ℕ} {K : ℝ}
    (s : Scale n) (hk : K ≤ (n:ℝ)^gap)
    (b : Allowance n s₀ s₁ h₀ h₁ K)
    (cl : Cost n l alphabetExp) :
    budget n l s₀ s₁ h₀ h₁ (Q n) (M n) (rounds n) (bins n) ≤
      (3+4*Real.log 128)*Real.sqrt n := by
  have kc : Cost n K gap := ⟨by linarith [b.one],hk⟩
  have ld := log_d_cost s
  have a₀ : Cost n s₀ (gap+(1/2-alpha+beta)) :=
    ⟨Nat.cast_nonneg _,b.marks₀.trans (kc.prod (s.npow _) s).2⟩
  have a₁ : Cost n s₁ (gap+(1/2-xi)) :=
    ⟨Nat.cast_nonneg _,b.marks₁.trans (kc.prod (s.npow _) s).2⟩
  have g₀ : Cost n (Real.log h₀) (gap+beta) :=
    ⟨Real.log_nonneg (by exact_mod_cast (show 1 ≤ h₀ from b.pos₀)),b.log₀.trans (kc.prod (s.npow _) s).2⟩
  have g₁ : Cost n (Real.log h₁) (3*gap) := by
    refine ⟨Real.log_nonneg (by exact_mod_cast (show 1 ≤ h₁ from b.pos₁)),?_⟩
    exact b.log₁.trans ((kc.prod s.log_cost s).up s (by norm_num [gap])).2
  have p₀ := a₀.prod (g₀.sum ld s (d:=beta+2*gap) (by norm_num [beta,gap])
    (by norm_num [beta,gap])) s
  have p₁ := a₁.prod (g₁.sum ld s (d:=8*gap) (by norm_num [gap]) (by norm_num [gap])) s
  have C₉ := s.const (by norm_num : (0:ℝ) ≤ 9) (by norm_num)
  have C₅ := s.const (by norm_num : (0:ℝ) ≤ 5) (by norm_num)
  have C₈ := s.const (by norm_num : (0:ℝ) ≤ 8) (by norm_num)
  have x := (C₉.prod cl s).over s (qbound s).2.1
  have y := (rounds_cost s).prod (C₅.prod (mbound s).2.2 s) s
  have z := (x.sum y s (d:=0.4999) (by norm_num [gap,alphabetExp]) (by norm_num [gap])).sum
    C₈ s (d:=0.49991) (by norm_num [gap]) (by norm_num [gap])
  have p₂ := z.prod ld s
  have sqrt {v e : ℝ} (h : Cost n v e) (le : e ≤ 1/2) : v ≤ Real.sqrt n := by
    rw [Real.sqrt_eq_rpow]; exact (h.up s le).2
  have c₀ := sqrt p₀ (by norm_num [gap,beta,alpha])
  have c₁ := sqrt p₁ (by norm_num [gap,xi])
  have c₂ := sqrt p₂ (by norm_num [gap])
  have p0 := b.pos₀
  have p1 := b.pos₁
  have dp : 0 < bins n := lt_of_lt_of_le (by decide) (bins_pos s)
  unfold budget
  rw [Nat.cast_mul h₀, Nat.cast_mul h₁, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  linarith only [c₀,c₁,c₂]

end Field
end
end Green27.Sparse
