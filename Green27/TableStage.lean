import Green27.TablePool

namespace Green27.Sparse
open Finset

namespace Tab
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def emptyFrame (G : Type*) [AddCommGroup G] : Frame G :=
  ⟨∅,∅,1,1,by decide,by decide⟩

theorem plain {M : Finset G} {r : ℕ} {x : G}
    (h : (emptyFrame G).Cheap M r x) : Word M r x := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  obtain ⟨w,_,rfl⟩ := ha
  have zero : (∑ i : (emptyFrame G).B, w i • i.val) = 0 := by
    have he : IsEmpty (emptyFrame G).B := by
      refine ⟨fun i => ?_⟩
      exact notMem_empty i.val i.property
    exact Finset.sum_of_isEmpty _
  rw [zero,zero_add] at e
  rw [e]; simpa [emptyFrame] using hb

structure Boot (A M D : Finset G) (U L j : ℕ) : Prop where
  st : Stage (emptyFrame G) A M D (32^j)
  debit : U*j + 3*D.card ≤ 3*A.card
  count : L*M.card ≤ A.card*j

theorem maximal_stage (A : Finset G) (U L : ℕ) (up : 0 < U) :
    ∃ M D j, Boot A M D U L j ∧ ∀ N, Saturated (emptyFrame G) M D N (32^j) L →
      (touched (emptyFrame G) M D N (32^j)).card < U := by
  classical
  let candidates := (range (3*A.card+1)).filter fun j => ∃ M D, Boot A M D U L j
  have init : Boot A ∅ A U L 0 := by
    refine ⟨⟨by simp,fun z hz => ⟨z,hz,by rw [sub_self];exact Frame.zero _⟩,
      fun z hz => ⟨z,hz,by rw [sub_self];exact Frame.zero _⟩⟩,by simp,by simp⟩
  have zero : 0 ∈ candidates := mem_filter.mpr
    ⟨mem_range.mpr (by omega),∅,A,init⟩
  obtain ⟨j,hj,top⟩ := candidates.exists_max_image id ⟨_,zero⟩
  obtain ⟨_,M,D,boot⟩ := mem_filter.mp hj
  refine ⟨M,D,j,boot,?_⟩
  intro N sat
  by_contra! large
  obtain ⟨D',ok,shrink⟩ := contract boot.st N
  have bill := sat.cost
  have d := boot.debit
  have c := boot.count
  have m : D.card ≤ A.card := by omega
  have steps : U*(j+1)+3*D'.card ≤ 3*A.card := by
    rw [Nat.mul_succ]; omega
  have change : Boot A (M ∪ N) D' U L (j+1) := by
    refine ⟨by rw [pow_succ'];exact ok,steps,?_⟩
    refine (Nat.mul_le_mul_left L (card_union_le _ _)).trans ?_
    have h' : (touched (emptyFrame G) M D N (32^j)).card ≤ D.card :=
      card_le_card (filter_subset _ _)
    rw [mul_add,Nat.mul_succ]
    omega
  have bound : j+1 ≤ 3*A.card := by
    have e := Nat.le_mul_of_pos_left (j+1) up
    omega
  have bad : j+1 ≤ j := top _ (mem_filter.mpr
    ⟨mem_range.mpr (by omega : j+1 < 3*A.card+1),_,_,change⟩)
  omega

end Tab
#print axioms Tab.maximal_stage

namespace Tab
noncomputable section

def U (n : ℕ) := ⌈(n:ℝ)^(1-beta)/10⌉₊
def L (n : ℕ) := up n (1/2+4*alpha)
def light (n : ℕ) := up n 0.4999999
def split (n : ℕ) := up n 0.999999
def budget₁ (n : ℕ) := up n 0.499999
def groups (n : ℕ) := up n 0.0000015
def budget₂ (n : ℕ) := up n 0.50001
def spare (n : ℕ) := up n 0.9999995
def width (n : ℕ) := up n 0.499994

variable {n : ℕ}
theorem u_bounds (s : Scale n) :
    0 < U n ∧ (n:ℝ)^(1-beta)/10 ≤ U n ∧
    (U n:ℝ) ≤ (n:ℝ)^(1-beta)/5 := by
  have p := Real.rpow_pos_of_pos s.pos (1-beta)
  have b : (10:ℝ) ≤ (n:ℝ)^(1-beta) :=
    ((s.const (by norm_num : (0:ℝ)≤10) (by norm_num)).up s (by norm_num [gap,beta])).2
  have l : (n:ℝ)^(1-beta)/10 ≤ U n := Nat.le_ceil _
  have e : (U n:ℝ) < (n:ℝ)^(1-beta)/10+1 := Nat.ceil_lt_add_one (by positivity)
  have a : (0:ℝ)<U n := lt_of_lt_of_le (by positivity) l
  exact ⟨by exact_mod_cast a,l,by linarith⟩

theorem Boot.limit {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A M D : Finset G} {j} (st : Boot A M D (U A.card) (L A.card) j)
    (s : Scale A.card) :
    D.card ≤ A.card ∧ (j:ℝ) ≤ 30*(A.card:ℝ)^beta ∧
      (M.card:ℝ) ≤ 30*(A.card:ℝ)^(1/2-alpha+beta) := by
  have debit := st.debit
  have p := s.pos
  have c : (U A.card:ℝ)*j ≤ 3*A.card := by
    exact_mod_cast (show U A.card*j ≤ 3*A.card by omega)
  have e := mul_le_mul_of_nonneg_right (u_bounds s).2.1 (Nat.cast_nonneg j : (0:ℝ)≤_)
  have bound : (j:ℝ) ≤ 30*(A.card:ℝ)^beta := by
    rw [Real.rpow_sub p,Real.rpow_one] at e
    apply le_of_mul_le_mul_left _ (div_pos p (Real.rpow_pos_of_pos p beta))
    have id : ((A.card:ℝ)/(A.card:ℝ)^beta) * (30*(A.card:ℝ)^beta) = 30*A.card := by
      have := Real.rpow_pos_of_pos p beta
      field_simp
    rw [id]
    linarith
  refine ⟨by omega,bound,?_⟩
  have q := s.round (a:=1/2+4*alpha) (by norm_num [alpha])
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos p (1/2+4*alpha))
  have count : (L A.card:ℝ) * M.card ≤ (A.card:ℝ)*j := by exact_mod_cast st.count
  refine (mul_le_mul_of_nonneg_right q.2.1 (Nat.cast_nonneg M.card : (0:ℝ)≤_)).trans
    (count.trans ((mul_le_mul_of_nonneg_left bound p.le).trans ?_))
  rw [mul_left_comm (A.card:ℝ),mul_left_comm _ (30:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  conv_lhs => lhs; rw [← Real.rpow_one (A.card:ℝ)]
  rw [← Real.rpow_add p,← Real.rpow_add p]
  exact Real.rpow_le_rpow_of_exponent_le s.lt.le (by norm_num [alpha,beta])

theorem Boot.fine {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A M D : Finset G} {j} (st : Boot A M D (U A.card) (L A.card) j)
    (s : Scale A.card) {P : Finset G} (hp : P.card ≤ 2*budget₁ A.card+1) :
    FineBounds A.card (M ∪ P).card 0 (20*32^j) 1 1000 := by
  have p := s.pos
  obtain ⟨_,eb,bill⟩ := st.limit s
  have a := s.round (a:=0.499999) (by norm_num)
  have m := (a.2.2.up s (show (0.499999:ℝ)+gap ≤ 1/2-alpha+beta by norm_num [gap,alpha,beta])).2
  have h : (P.card:ℝ) ≤ 2*(up A.card 0.499999:ℝ)+1 := by exact_mod_cast hp
  have b : 1 ≤ (A.card:ℝ)^(1/2-alpha+beta) :=
    Real.one_le_rpow s.lt.le (by norm_num [alpha,beta])
  have c : ((M ∪ P).card:ℝ) ≤ (M.card:ℝ)+P.card := by exact_mod_cast card_union_le M P
  refine ⟨by linarith, by push_cast; positivity,?_,?_⟩
  · push_cast
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
    have l₁ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<20)
    have l₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)
    have one := Real.one_le_rpow s.lt.le (show 0 ≤ beta by norm_num [beta])
    linarith only [l₁,eb,one,mul_le_mul_of_nonneg_left l₂ (Nat.cast_nonneg j : (0:ℝ)≤_)]
  · rw [Nat.cast_one]
    exact Real.one_le_rpow s.lt.le (by norm_num)

end
end Tab
#print axioms Tab.Boot.fine

namespace Tab
variable {n m : ℕ}
theorem ext_size (s : Scale n) :
    (↑(2*budget₂ n:ℕ):ℝ) ≤ (n:ℝ)^(0.50002:ℝ) ∧
    (↑(U n+2*spare n:ℕ):ℝ) ≤ (n:ℝ)^(1-beta) := by
  have two := s.const (by norm_num : (0:ℝ)≤2) (by norm_num)
  have a := s.round (a:=0.50001) (by norm_num)
  have b := s.round (a:=0.9999995) (by norm_num)
  push_cast
  refine ⟨((two.prod a.2.2 s).up s (by norm_num [gap])).2,?_⟩
  have e := (((s.const (by norm_num : (0:ℝ)≤4) (by norm_num)).prod b.2.2 s).up s
    (b:=1-beta) (by norm_num [gap,beta])).2
  change (U n:ℝ) + 2 * (up n 0.9999995:ℝ) ≤ _
  linarith only [(u_bounds s).2.2,e,Nat.cast_nonneg (U n) (α:=ℝ)]

theorem deal (s : Scale n) (mle : m ≤ n) :
    Deal m (light n) (split n) (L n) (budget₁ n) (groups n) (budget₂ n) (spare n) (width n) := by
  obtain ⟨pp₁,L₁,_⟩ := s.round (a:=0.499999) (by norm_num)
  obtain ⟨_,L₂,c₂⟩ := s.round (a:=0.0000015) (by norm_num)
  obtain ⟨pp₃,L₃,_⟩ := s.round (a:=0.4999999) (by norm_num)
  obtain ⟨_,L₄,_⟩ := s.round (a:=0.999999) (by norm_num)
  obtain ⟨_,L₅,c₅⟩ := s.round (a:=0.499994) (by norm_num)
  obtain ⟨_,L₆,_⟩ := s.round (a:=0.50001) (by norm_num)
  obtain ⟨_,L₇,_⟩ := s.round (a:=0.9999995) (by norm_num)
  have w := (s.round (a:=1/2+4*alpha) (by norm_num [alpha])).2.2
  have mc : Cost n m 1 := ⟨by positivity,by simpa using (Nat.cast_le (α:=ℝ)).mpr mle⟩
  have two := s.const (by norm_num : (0:ℝ)≤2) (by norm_num)
  have eight := s.const (by norm_num : (0:ℝ)≤8) (by norm_num)
  have prod (x y : ℕ) {u v : ℝ} (b₁ : (n:ℝ)^u ≤ x) (b₂ : (n:ℝ)^v ≤ y) :
      (n:ℝ)^(u+v) ≤ (x:ℝ)*y := by
    rw [Real.rpow_add s.pos]
    exact mul_le_mul b₁ b₂ (Real.rpow_nonneg s.pos.le _) (Nat.cast_nonneg _)
  have f := ((two.prod c₂ s).sum two s (d:=0.0000016)
    (by norm_num [gap]) (by norm_num [gap])).times 2 s
  have t := c₅.sum (two.prod w s) s (d:=0.50000001)
    (by norm_num [gap]) (by norm_num [gap,alpha])
  refine ⟨pp₁,pp₃,?_,?_,?_,?_⟩
  · have z := mul_le_mul (prod _ _ L₁ L₂) L₃ (Real.rpow_nonneg s.pos.le _)
      (by positivity)
    rw [← Real.rpow_add s.pos] at z
    have h := ((mc.prod eight s).up s
      (b:=0.499999+0.0000015+0.4999999) (by norm_num [gap])).2.trans z
    exact_mod_cast h
  · have a := f.prod ((two.prod c₅ s).prod (two.prod w s) s) s
    have b := (a.up s (b:=0.999999) (by norm_num [gap,alpha])).2.trans L₄
    exact_mod_cast b
  · have a := f.prod (mc.prod (eight.prod (mc.prod t s) s) s) s
    have b := mul_le_mul L₆ (prod _ _ L₇ L₄) (Real.rpow_nonneg s.pos.le _) (Nat.cast_nonneg _)
    rw [← Real.rpow_add s.pos] at b
    have c := lt_of_le_of_lt a.2 ((Real.rpow_lt_rpow_of_exponent_lt s.lt
      (by norm_num [gap])).trans_le b)
    exact_mod_cast c
  · have b := mul_le_mul L₆ (prod _ _ L₇ L₅) (Real.rpow_nonneg s.pos.le _) (Nat.cast_nonneg _)
    rw [← Real.rpow_add s.pos] at b
    have c := lt_of_le_of_lt (mc.prod mc s).2
      ((Real.rpow_lt_rpow_of_exponent_lt s.lt (by norm_num)).trans_le b)
    exact_mod_cast c

end Tab
#print axioms Tab.deal

namespace Tab
open Field
variable {p : ℕ} [Fact p.Prime] {A M D : Finset (ZMod p)} {j : ℕ}

theorem Boot.orders (st : Boot A M D (U A.card) (L A.card) j)
    (s : Scale A.card) (large : (3+4*Real.log 128)*Real.sqrt A.card < Real.log p) :
    (emptyFrame (ZMod p)).Orders M (32^j) := by
  let H := 20*32^j
  have b : FineBounds A.card M.card 0 H 1 1000 :=
    by simpa [H] using st.fine s (P:=∅) (by simp)
  let F : Frame (ZMod p) := ⟨M,∅,H,1,by unfold H; positivity,by decide⟩
  have allow : Allowance A.card F.B.card F.S.card F.b F.s 1000 := by
    have e := standard_bounds (by norm_num) s.big b
    have pos : 1 ≤ H := by change 0 < 20*(32:ℕ)^j; positivity
    simpa [F, max_eq_left pos, max_eq_left (by norm_num : (1:ℝ) ≤ 1000)] using e
  obtain ⟨t,sm⟩ := Extend.order s ((s.const (by norm_num : (0:ℝ) ≤ 1000+200) (by norm_num)).2)
    allow (r:=1) (by decide) (by exact Nat.one_le_pow _ _ (by decide))
    (M:=∅) (by simp) large
  refine ⟨t,fun z hz => sm z ⟨z,0,?_,Word.empty,by simp⟩⟩
  change Word M (20*32^j*1) z
  exact (plain hz).raise (by omega)

theorem Boot.finished (st : Boot A M D (U A.card) (L A.card) j)
    (s : Scale A.card) (nus : NoUniqueSums A)
    {B C R : Finset (ZMod p)}
    (b : B.card ≤ 2*budget₁ A.card+1)
    (hc : C.card ≤ 2*budget₂ A.card) (hr : R.card ≤ U A.card+2*spare A.card)
    (covers : ∀ z ∈ A, (emptyFrame (ZMod p)).Given C (M ∪ B) (20*32^j) z ∨
      ∃ x ∈ R, (emptyFrame (ZMod p)).Cheap (M ∪ B) (20*32^j) (z-x)) :
    Real.log p ≤ (3+4*Real.log 128)*Real.sqrt A.card := by
  have rep : PartialRepresentation A C R (M ∪ B) ∅ (20*32^j) 1 := by
    intro z hz
    rcases covers z hz with ⟨u,hu,v,hv,h⟩|⟨x,hx,h⟩
    · exact Or.inl ⟨_,hu,_,hv,_,0,plain h,Word.empty,by abel⟩
    · exact Or.inr ⟨_,hx,_,0,plain h,Word.empty,by abel⟩
  have cond : max (1000:ℝ) 1 + 200 ≤ (A.card:ℝ)^gap :=
    (s.const (by norm_num) (by norm_num)).2
  exact extension_large s (by norm_num) cond nus
    ((Nat.cast_le.mpr hc).trans (ext_size s).1)
    ((Nat.cast_le.mpr hr).trans (ext_size s).2)
    (st.fine s b) rep

structure Residual (A : Finset (ZMod p)) where
  T : Table (ZMod p)
  M : Finset (ZMod p)
  N : Finset (ZMod p)
  I : Finset (ZMod p)
  j : ℕ
  boot : Boot A M T.D (U A.card) (L A.card) j
  size : U A.card < T.D.card
  sat : Saturated (emptyFrame (ZMod p)) M T.D N (32^j) (L A.card)
  valid : Accurate T (emptyFrame (ZMod p)) M (8*32^j)
  keep : I = T.D \ touched (emptyFrame (ZMod p)) M T.D N (32^j)
  loss : (touched (emptyFrame (ZMod p)) M T.D N (32^j)).card < U A.card
  no : ¬T.ChartWitness (emptyFrame (ZMod p)) M I (32^j) (light A.card) (split A.card)

/-- Start with the whole NUS set. If its logarithm violates the fixed
bound, only the non-conflict table can survive. -/
theorem residual (s : Scale A.card) (nus : NoUniqueSums A)
    (large : (3+4*Real.log 128)*Real.sqrt A.card < Real.log p) : Nonempty (Residual A) := by
  classical
  obtain ⟨M,D,j,st,best⟩ := maximal_stage A (U A.card) (L A.card) (u_bounds s).1
  by_cases small : D.card ≤ U A.card
  · exfalso
    apply large.not_ge
    apply st.finished s nus (B:=∅) (C:=∅) (R:=D) (by simp) (by simp) (by omega)
    intro z hz
    obtain ⟨x,hx,e⟩ := st.st.cover _ hz
    exact Or.inr ⟨x,hx,e.incl subset_union_left (by omega)⟩
  obtain ⟨T,eq,valid⟩ := prepare nus st.st (st.orders s large)
  subst D
  obtain ⟨N,sat⟩ := saturate (emptyFrame (ZMod p)) M T.D (32^j) (L A.card)
  have loss := best N sat
  let I := T.D \ touched (emptyFrame (ZMod p)) M T.D N (32^j)
  refine ⟨⟨T,M,N,I,j,st,lt_of_not_ge small,sat,valid,rfl,loss,?_⟩⟩
  intro w
  obtain ⟨B,C,R,b,c,a,old⟩ := chart_reduction nus st.st valid sat rfl w (deal s (st.limit s).1)
  exact large.not_ge (st.finished s nus b c (le_trans a (Nat.add_le_add_right loss.le _)) old)

end Tab
#print axioms Tab.residual

end Green27.Sparse
