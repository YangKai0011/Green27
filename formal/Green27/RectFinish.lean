import Green27.RectHigh

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Completion
open Green27.Sparse.Field
variable {p n : ℕ} [Fact p.Prime]
def radius (n : ℕ) := (n:ℝ)^(-200:ℝ)

theorem budget {d : ℕ} (s : Scale n) (l : (d:ℝ) ≤ (n:ℝ)^(1-8*xi)) :
    ∃ m : ℕ, 0 < m ∧ d+1 ≤ m^2 ∧
    d*23^(Extend.steps n) < 8*24^(Extend.steps n) ∧
    radius n * 8^(Extend.steps n) < 1/32 ∧
    (↑(Extend.steps n*(5*m)+8:ℕ):ℝ) ≤ (n:ℝ)^(1/2-xi) := by
  let m := up n (1/2-3*xi)
  obtain ⟨q,k,b⟩ := s.round (by norm_num [xi] : 0 ≤ 1/2-3*xi)
  have one := s.const (by norm_num : (0:ℝ) ≤ 1) (by norm_num)
  have v := (Cost.sum (show Cost n d (1-8*xi) from ⟨by positivity,l⟩) one s
    (d:=(1/2-3*xi)+(1/2-3*xi)) (by norm_num [xi,gap]) (by norm_num [xi,gap])).2
  rw [Real.rpow_add s.pos] at v
  have f := s.const (by norm_num : (0:ℝ) ≤ 5) (by norm_num)
  have e := s.const (by norm_num : (0:ℝ) ≤ 8) (by norm_num)
  obtain ⟨t,u,y⟩ := Extend.step_size s
  refine ⟨m,q,?_,?_,?_,?_⟩
  · unfold m;rw [sq]
    exact_mod_cast v.trans (mul_le_mul k k (Real.rpow_nonneg s.pos.le _) (Nat.cast_nonneg _))
  · have d₁ : d ≤ n := by
      have p := l.trans (Real.rpow_le_rpow_of_exponent_le s.lt.le
        (show 1-8*xi ≤ 1 by norm_num [xi]))
      rw [Real.rpow_one] at p;exact_mod_cast p
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ d₁) (t.trans_le
      (le_mul_of_one_le_left (by omega) (by decide)))
  · have positive := s.pos
    have h : (8:ℝ)^Extend.steps n ≤ (n:ℝ)^(189:ℝ) := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow,Real.log_rpow positive]
      linarith only [u,mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)) (Nat.cast_nonneg (Extend.steps n) (α:=ℝ))]
    have h₀ : (32:ℝ) < (n:ℝ)^(11:ℝ) := by
      refine lt_of_lt_of_le (by norm_num : (32:ℝ)<10^20) (s.huge.trans ?_)
      exact Real.rpow_le_rpow_of_exponent_le s.lt.le (by norm_num [gap])
    unfold radius
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by positivity)) ?_
    rw [← Real.rpow_add positive,show (-200:ℝ)+189= -11 by norm_num,
      Real.rpow_neg positive.le,← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) h₀
  unfold m
  push_cast
  exact ((y.prod (f.prod b s) s).sum e s (by norm_num [gap,xi]) (by norm_num [gap,xi])).2

theorem at_scale {A D : Finset (ZMod p)} (s : Scale A.card) (nus : Green27.NoUniqueSums A)
    (sub : D ⊆ A) (sz : (D.card:ℝ) ≤ (A.card:ℝ)^(1-8*xi))
    (ok : Turn (ZMod p) → Prop) (bd : ∀ t, ok t → t.Bounded)
    (cover : ∀ z ∈ A, (∀ t, ok t → |t.f z| ≤ 1/16) ∨
      ∃ x ∈ D, ∀ t, ok t → |t.f (z-x)| ≤ radius A.card)
    (test : ∀ N : Finset (ZMod p), (N.card:ℝ) ≤ (A.card:ℝ)^(1/2-xi) →
      ∃ t, ok t ∧ t.Small N (radius A.card)) : False := by
  obtain ⟨m,v,l,h,r,c⟩ := budget s sz
  have a := s.pos
  let P : Regime (ZMod p) := ⟨ok,bd,radius A.card,by unfold radius;positivity⟩
  have st : P.State A ∅ D D (radius A.card) := by
    refine ⟨Subset.rfl,?_,?_,fun _ x y => (y x).elim,le_rfl⟩
    · intro z hz
      rcases cover z hz with u|⟨x,hx,t⟩
      · exact .inl (fun w hw _ => u w hw)
      exact .inr ⟨x,hx,fun w hw _ => t w hw⟩
    intro x hx
    exact ⟨x,sub hx,fun t _ _ => by rw [sub_self,t.zero,abs_zero];exact P.pos⟩
  apply st.finish nus v _ l h r
  intro N hn
  simp only [card_empty,zero_add] at hn
  exact test N ((Nat.cast_le.mpr hn).trans c)
end Completion
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Completion.budget
#print axioms Green27.Repair.Rectangle.Completion.at_scale

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Completion
open Green27.Sparse.Field
variable {p n : ℕ} [Fact p.Prime]
def extend (L : Marks p) (N : Finset (ZMod p)) : Marks p :=
  ⟨L.S,L.U ∪ N,L.h,max L.k 1⟩

theorem extend_allowed (L : Marks p) (N : Finset (ZMod p)) {K : ℝ} (kp : 0 < K)
    (s : Scale n) (h : L.allowed n K) (l : (N.card:ℝ) ≤ (n:ℝ)^(1/2-xi)) :
    (extend L N).allowed n (K+1) := by
  refine ⟨h.1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),?_,
    h.2.2.1.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))),?_⟩
  · have v : ((L.U ∪ N).card:ℝ) ≤ (L.U.card:ℝ)+N.card := by exact_mod_cast card_union_le L.U N
    exact v.trans (by linarith only [l,h.2.1])
  change (↑(max L.k 1):ℝ) ≤ _
  rw [Nat.cast_max,Nat.cast_one]
  exact max_le (h.2.2.2.trans (Real.rpow_le_rpow_of_exponent_le s.lt.le (by linarith)))
    (Real.one_le_rpow s.lt.le (by positivity))

theorem incl {L : Marks p} {z} (u : L.contains z) (N) : (extend L N).contains z := by
  obtain ⟨a,b,l,h,e⟩ := u
  exact ⟨a,b,l,h.extend subset_union_left (le_max_left _ _),e⟩

theorem word_abs {D : Finset (ZMod p)} {x : ZMod p} {r : ℕ} (t : Turn (ZMod p))
    (b : t.Bounded) {ε : ℝ} (ep : 0 < ε) (m : t.Small D ε) (h : Word D r x) :
    |t.f x| ≤ r*ε := by
  obtain ⟨f,u,rfl⟩ := h
  refine (t.triangle_sum b _ _).trans ((sum_le_sum (s:=univ) (fun i _ =>
    (t.norm_zsmul b _ (f i)).trans (mul_le_mul_of_nonneg_left
      (m i.val i.property) (Nat.cast_nonneg _)))).trans ?_)
  rw [← sum_mul,← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr u) ep.le

def Valid (L : Marks p) (D : Finset (ZMod p)) (ε κ : ℝ) (n : ℕ) (t : Turn (ZMod p)) :=
  t.Bounded ∧ t.Small D ε ∧ ∀ f, L.contains f → |t.f f| ≤ (n:ℝ)^(-κ)

theorem completion {A D R : Finset (ZMod p)} (L : Marks p)
    {K ε κ C : ℝ} {r : ℕ} (kp : 0 < K) (ep : 0 < ε) (tiny : (r:ℝ)*ε ≤ 1/32)
    (k : 200 ≤ κ) (s : Scale A.card) (nus : Green27.NoUniqueSums A) (base : L.allowed A.card K)
    (sub : R ⊆ A) (size : (R.card:ℝ) ≤ (A.card:ℝ)^(1-8*xi))
    (cover : ∀ z ∈ A,
      (∃ x y, Word D r x ∧ L.contains y ∧ z=x+y) ∨
      ∃ x ∈ R, L.contains (z-x) ∨
        ∀ N, (extend L N).allowed A.card (K+1) →
          ∀ t, Valid (extend L N) D ε κ A.card t → |t.f (z-x)| ≤ radius A.card)
    (admitTests : ∀ M : Marks p, M.allowed A.card (K+1) →
      Real.log p ≤ C*Real.sqrt A.card ∨ Rows.Simultaneous D id M A.card ε κ) :
    Real.log p ≤ C*Real.sqrt A.card := by
  by_contra huge
  have small : (A.card:ℝ)^(-κ) ≤ radius A.card :=
    Real.rpow_le_rpow_of_exponent_le s.lt.le (by linarith)
  have lim : radius A.card ≤ 1/32 := by
    obtain ⟨_,_,_,_,h,_⟩ := budget s size
    have a := s.pos
    exact le_trans (le_mul_of_one_le_right (show 0 ≤ radius A.card by unfold radius;positivity)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8))) h.le
  let ok (t : Turn (ZMod p)) := ∃ N, (extend L N).allowed A.card (K+1) ∧ Valid (extend L N) D ε κ A.card t
  apply at_scale s nus sub size ok (by rintro t ⟨_,_,u⟩;exact u.1)
  · intro z hz
    rcases cover z hz with ⟨x,y,u,v,rfl⟩|⟨x,hx,a⟩
    · left
      rintro t ⟨N,_,l⟩
      exact (t.tri l.1 x y).trans (by
        linarith only [word_abs t l.1 ep l.2.1 u,l.2.2 y (incl v N),small,tiny,lim])
    right
    refine ⟨x,hx,?_⟩
    rintro t ⟨N,b,l⟩
    rcases a with v|v
    · exact (l.2.2 _ (incl v N)).trans small
    exact v N b t l
  intro N n
  have a := extend_allowed L N kp s base n
  obtain ⟨j,ne,u,v⟩ := (admitTests _ a).resolve_left huge
  refine ⟨turn j ne,⟨N,a,bounded _ _,u,v⟩,fun x hx => ?_⟩
  exact (v x ⟨0,x,Word.empty,(Word.letter (mem_union_right _ hx)).raise
    (le_max_right _ _),(zero_add x).symm⟩).trans small
end Completion
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Completion.completion
