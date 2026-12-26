import Green27.ExactBounds

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Exact
open Green27.Sparse.Field
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Strict.Residual A)
def offsets : Marks p := ⟨w.M,∅,w.height,0⟩
def error (e : labels w) := w.err e.val.1 e.val.2
theorem accurate : (rows w).Accurate Subtype.val (error w) (offsets w) := by
  intro e
  refine ⟨⟨_,0,w.error (kept w e),⟨fun _ => 0,by simp,by simp⟩,by rw [add_zero];rfl⟩,?_⟩
  change e.val.1+e.val.2=w.next e.val.1 e.val.2+w.leaf e.val.1 e.val.2+w.err e.val.1 e.val.2
  rw [Strict.Residual.err,add_sub_cancel]

theorem fine_error (s : Scale A.card) {N x y}
    (h : w.labelsCode s N x=w.labelsCode s N y)
    (z : ZMod p) (m : (offsets w).contains z) :
    8*|phase (x-y) z| ≤ 1/(A.card:ℝ) := by
  by_cases ne : x=y
  · simp [ne,phase]
  obtain ⟨u,v,b,c,rfl⟩ := m
  have vu : v=0 := by
    change Word ∅ 0 v at c
    obtain ⟨f,_,e⟩ := c
    simpa using e.symm
  rw [vu,add_zero]
  have small : (turn _ (sub_ne_zero.mpr ne)).Small w.M (1/(↑(w.height*bins A.card:ℕ):ℝ)) :=
    w.base_fine s h
  have k : |phase (x-y) u| ≤ 1/(bins A.card:ℝ) :=
    (turn _ _).word (bounded _ _) w.htpos (by have := bins_pos s;omega) small b
  refine (mul_le_mul_of_nonneg_left k (by norm_num : (0:ℝ) ≤ 8)).trans ?_
  have r : 8*A.card ≤ bins A.card :=
    le_trans (Nat.mul_le_mul_right _ (by norm_num : 8 ≤ 10000))
      (Nat.le_mul_of_pos_right _ (by positivity))
  have bp : 0 < (bins A.card:ℝ) := by
    exact_mod_cast (show 0 < bins A.card by have := bins_pos s;omega)
  rw [← mul_div_assoc,div_le_div_iff₀ bp s.pos,mul_one,one_mul]
  exact_mod_cast r

def Test (N : Finset (ZMod p)) :=
  ∃ t : Turn (ZMod p), t.Bounded ∧ t.Small w.M (1/(w.binN:ℝ)) ∧
    t.Small (reps w) (1/32) ∧ t.Small N (1/(bins A.card:ℝ))

theorem cap (s : Scale A.card) {C : ℝ} (pack : (rows w).Packs plan C)
    (sl : scale plan (nV w.T.D) ≤ 1/32) (N : Finset (ZMod p)) (no : ¬Test w N)
    (y : ZMod p) :
    ((univ.filter fun x => w.labelsCode s N x = w.labelsCode s N y).card:ℝ)
        ≤ Real.exp (C*Real.sqrt (nV w.T.D)) := by
  let B := univ.filter fun x => w.labelsCode s N x = w.labelsCode s N y
  let f (x : ZMod p) (i : w.T.D) := chi x i.val
  have e (x) (hx : x ∈ B) (z) (hz : z ∈ B) (ne : x ≠ z) :
      ∃ i ∈ good w, scale plan (nV w.T.D) ≤ ‖f x i-f z i‖ := by
    by_contra! t
    have k := (mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm
    apply no
    refine ⟨_,bounded (x-z) (sub_ne_zero.mpr ne),
      Field.same (w.bins_ok s) ne (congrArg Prod.fst k),?_,
      Field.same (bins_pos s) ne (congrArg Prod.snd k)⟩
    intro a ha
    obtain ⟨i,b,rfl⟩ := mem_image.mp ha
    change |phase (x-z) i.val| ≤ 1/32
    have q := t i b
    unfold f at q
    linarith [phase_small x z i.val ne]
  have inj : Set.InjOn f B := by
    intro x hx z hz a
    by_contra n
    obtain ⟨i,_,r⟩ := e x hx z hz n
    rw [a,sub_self,norm_zero] at r
    exact (Real.rpow_pos_of_pos (positive w) (-plan.Δ/8)).not_ge r
  have l : 1 ≤ nV w.T.D := by rw [sz];exact_mod_cast w.size_pos
  have a := pack (fun j => chi y (error w j)) (fun _ => norm_chi _ _) (↑(B.image f))
    (by
      intro z hz
      obtain ⟨i,h,rfl⟩ := mem_image.mp hz
      exact (rows w).family (accurate w) plan l (upper w s) (fine_error w s (mem_filter.mp h).2))
    (by
      intro v hv z hz n
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      exact e x hx u hu (fun k => n (congrArg _ k)))
  have q := a.2
  rw [Set.ncard_coe_finset,card_image_of_injOn inj] at q
  exact q
end Exact
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Exact.accurate
#print axioms Green27.Repair.Rectangle.Exact.cap

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Exact
open Green27.Sparse.Field
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Strict.Residual A)
theorem testing (s : Scale A.card) {C : ℝ} (cp : 0 < C)
    (pack : (rows w).Packs plan C) (sl : scale plan (nV w.T.D) ≤ 1/32)
    (big : (C+2)*Real.sqrt A.card < Real.log p)
    (N : Finset (ZMod p)) (small : N.card ≤ Tab.fee A.card) : Test w N := by
  by_contra no
  obtain ⟨y,h⟩ := pick (w.labelsCode s N)
  have k := cap w s pack sl N no y
  let q : ℝ := (w.binN:ℝ)^w.M.card*(bins A.card:ℝ)^N.card
  have b : 0 < w.binN := by have := w.bins_ok s;omega
  have z : 0 < bins A.card := by have := bins_pos s;omega
  have qp : 0 < q := by unfold q;positivity
  have r : Real.log q ≤ 2*Real.sqrt A.card := by
    rw [show q = (w.binN:ℝ)^w.M.card*(bins A.card:ℝ)^N.card from rfl,
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    exact w.fee_bound s small
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
    Nat.cast_mul,Nat.cast_pow] at h
  have pp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have l := Real.log_le_log pp (h.trans (mul_le_mul_of_nonneg_right k qp.le))
  rw [Real.log_mul (by positivity) qp.ne',Real.log_exp] at l
  linarith only [big,l,r,mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (upper w s)) cp.le]

def Partition (A D M : Finset (ZMod p)) (h : ℕ) :=
  D ⊆ A ∧ ∃ f : A → D, (∀ x : A, x.val ∈ D → (f x).val=x.val) ∧
    ∀ x : A, Word M h (x.val-(f x).val)

theorem blocks : Partition A w.T.D w.M w.height := by
  refine ⟨w.boot.live,?_⟩
  have ex (x : A) : ∃ y : w.T.D, (x.val ∈ w.T.D → y.val=x.val) ∧
      Word w.M w.height (x.val-y.val) := by
    by_cases t : x.val ∈ w.T.D
    · exact ⟨⟨_,t⟩,fun _ => rfl,by simp [Word.empty]⟩
    obtain ⟨y,m,k⟩ := w.boot.st.cover _ x.property
    refine ⟨⟨y,m⟩,fun e => (t e).elim,(plain k).raise ?_⟩
    unfold Strict.Residual.height;omega
  choose f a b using ex
  exact ⟨f,a,b⟩

def Reduction : Prop :=
  ∀ n : ℕ, Scale n → ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
    A.card=n → Green27.NoUniqueSums A →
    Real.log p ≤ (3+4*Real.log 128)*Real.sqrt n ∨
    ∃ (D M : Finset (ZMod p)) (h : ℕ) (E : Type) (_ : Fintype E)
        (T : Rows D E) (F : E → ZMod p),
      (n:ℝ)^(1-beta/2) < (D.card:ℝ) ∧ Partition A D M h ∧
      FineBounds n M.card 0 h 1 1000 ∧ TableBounds T ∧
      (∀ e j x z, T.heavy e x z ↔ T.heavy j x z) ∧
      (∀ e, Word M h (F e) ∧ (T.l e).val+(T.r e).val=(T.u e).val+(T.v e).val+F e)

theorem reduction : Reduction := by
  intro n s p hp A eq nus
  subst n
  apply or_iff_not_imp_left.mpr
  intro h
  obtain ⟨w⟩ := Strict.residual s nus (lt_of_not_ge h)
  have gt := w.many s nus (lt_of_not_ge h)
  refine ⟨w.T.D,w.M,w.height,labels w,inferInstance,rows w,error w,gt,blocks w,?_,
    data w s (by rw [sz];exact gt.le),fun _ _ _ _ => Iff.rfl,?_⟩
  · simpa [Strict.Residual.height] using w.boot.fine s (P:=∅) (by simp)
  intro e
  exact ⟨w.error (kept w e),(accurate w e).2⟩

open Green27.Closure

/-- This proof reuses table reduction and completion, but invokes the general
rectangle criterion and the weighted repair tree theorem for the main case. -/
theorem large : LargeSetEstimate := by
  obtain ⟨N,C,cp,h⟩ := table_packing params μ μp 30 (by norm_num)
  obtain ⟨J,t⟩ := low_scale plan (by norm_num : (0:ℝ)<1/32)
  obtain ⟨n₀,u⟩ := Scale.huge_for (max (lossCost plan 30 μ) (max (N:ℝ) J))
  let B := max (3+4*Real.log 128) (C+2)
  have cb : C+2 ≤ B := le_max_right _ _
  refine ⟨B,by linarith,n₀,?_⟩
  intro p hp _ A nus hn
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨s,k⟩ := u _ hn
  obtain ⟨cost,top⟩ := max_le_iff.mp k
  by_contra! high
  have old := lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (show 3+4*Real.log 128 ≤ B from le_max_left _ _) (Real.sqrt_nonneg A.card)) high
  obtain ⟨w⟩ := Strict.residual s nus old
  have l : (A.card:ℝ)^(1-beta/2) ≤ nV w.T.D := by rw [sz];exact (w.many s nus old).le
  have m : max (N:ℝ) J ≤ nV w.T.D :=
    top.trans ((Real.rpow_le_rpow_of_exponent_le (le_of_lt s.lt) (by norm_num [gap,beta])).trans l)
  obtain ⟨sn,sj⟩ := max_le_iff.mp m
  obtain ⟨f,b⟩ := h w.T.D (labels w) (rows w) (Nat.cast_le.mp sn) (bounds (data w s l)) (data w s l).loss
  exact w.close s nus (reps w) (bad_reps w s cost f)
    (testing w s cp b (t _ (Nat.cast_le.mp sj))
      ((mul_le_mul_of_nonneg_right cb (Real.sqrt_nonneg _)).trans_lt high))

theorem lower : FixedLower := lower_iff_large.mpr large
theorem prime_field : Theorem11 := theorem11_iff_lower.mpr lower
end Exact
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Exact.reduction
#print axioms Green27.Repair.Rectangle.Exact.testing
#print axioms Green27.Repair.Rectangle.Exact.large
#print axioms Green27.Repair.Rectangle.Exact.lower
#print axioms Green27.Repair.Rectangle.Exact.prime_field
