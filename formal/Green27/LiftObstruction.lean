import Green27.LiftGrowth

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Coding
variable {I G : Type} [DecidableEq I] [Fintype I] [AddCommGroup G] [DecidableEq G]
open Layers
theorem signed_inclusion (A : Finset G) (h : ℕ) :
    ∀ x ∈ sumset A h, Word A h x := by
  intro x hx
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  let t := (u : Multiset A)
  have f (s : Multiset A) : (∑ i : A, (s.count i:ℤ) • i.val) = (s.map Subtype.val).sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons i s ih =>
      simp only [Multiset.count_cons,Nat.cast_add,add_smul,sum_add_distrib,ih,
        Multiset.map_cons,Multiset.sum_cons]
      simp [ite_smul,add_comm]
  refine ⟨fun i => (t.count i:ℤ),?_,f t⟩
  have k : ∑ i : A, t.count i = h := by
    rw [← sum_subset (subset_univ t.toFinset) (f:=fun i => t.count i) (fun i _ n =>
      Multiset.count_eq_zero.mpr (by simpa using n)),Multiset.toFinset_sum_count_eq]
    exact Sym.card_coe
  simpa using k.le

theorem finite_words (A : Finset G) (h : ℕ) : {x | Word A h x}.Finite := by
  let B := Set.Icc (-(h:ℤ)) (h:ℤ)
  haveI : Finite B := Set.finite_coe_iff.mpr (Set.finite_Icc _ _)
  let f (w : A → B) := ∑ i : A, (w i).val • i.val
  apply (Set.finite_range f).subset
  rintro _ ⟨w,t,rfl⟩
  have k (i : A) : w i ∈ B := by
    have e : (w i).natAbs ≤ h :=
      (single_le_sum (f:=fun j => (w j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans t
    apply abs_le.mp
    rw [← Int.natCast_natAbs]
    exact_mod_cast e
  exact ⟨fun i => ⟨w i,k i⟩,rfl⟩

variable {b θ ε C : ℝ} {d Q : ℕ}
theorem lower_transfer (big : 5 ≤ Q) (n : 2 ≤ d) (k : d ≤ Q) (tp : 0 < θ)
    (tu : θ ≤ 1) (l : 2/θ ≤ d) {A : Finset G} (h : specification A Q d)
    {S : Finset G} (sub : S ⊆ A) (dense : θ*A.card ≤ (S.card:ℝ)) :
    (θ/2)*d*Real.log Q ≤ Real.log ((sumset S A.card).card:ℝ) := by
  have dp : 0 < (d:ℝ) := by positivity
  let r := ⌈θ*d⌉₊
  have r1 : 1 ≤ r := Nat.ceil_pos.mpr (by positivity)
  have rd : r ≤ d := Nat.ceil_le.mpr (mul_le_of_le_one_left dp.le tu)
  have v := h.2.2.2.2.2 A.card (by rw [h.1];exact (show 0 < d*Q by positivity)) le_rfl θ tp tu _ sub dense
  have t := many_sums (Q:=Q) r1 rd
  rw [Nat.choose_symm_of_eq_add (show r+d*Q-1 = d*Q+(r-1) by omega),add_comm r] at t
  change (A.card+r-1).choose (r-1) ≤ _ at v
  rw [h.1] at v ⊢
  have e : (Q:ℝ)^(r-1) ≤ (sumset S (d*Q)).card := by exact_mod_cast t.trans v
  have m := Real.log_le_log (by positivity) e
  rw [Real.log_pow,Nat.cast_sub r1,Nat.cast_one] at m
  rw [div_le_iff₀ tp] at l
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg
    (by exact_mod_cast (by omega : 1 ≤ Q)))) m
  unfold r;linarith [Nat.le_ceil (θ*d)]

def violation (A : Finset G) (d : ℕ) (θ ε C : ℝ) :=
  Additive.differences A d ∧ (d:ℝ) ≤ ε*Real.sqrt A.card ∧
  (∀ x ∈ A, A.card ≤ 1000*(A.filter (Additive.repeated A x)).card) ∧
  ∀ S ⊆ A, θ*A.card ≤ (S.card:ℝ) →
    C*Real.sqrt A.card < Real.log ((sumset S A.card).card:ℝ) ∧
    (let Y := {x | Word S A.card x}; Y.Finite ∧ C*Real.sqrt A.card < Real.log (Y.ncard:ℝ))

theorem explicit_failure (p : 0 < b) (u : b < 1) (tp : 0 < θ) (tu : θ ≤ 1)
    (ep : 0 < ε) (cp : 0 < C) :
    ∀ N : ℕ, ∃ Q d : ℕ, Q.Prime ∧ N ≤ Q ∧ d=width b Q ∧
      (∃ A : Finset ℤ, specification A Q d ∧ violation A d θ ε C) ∧
      ∀ p : ℕ, p.Prime → (4*(d*Q)*Q+1)^(d+2) < p →
        ∃ A : Finset (ZMod p), specification A Q d ∧ violation A d θ ε C := by
  intro N
  obtain ⟨N₀,H⟩ := integer_lifts
  obtain ⟨N₁,J⟩ := width_large p u (2/θ)
  obtain ⟨N₂,L⟩ := eventual_power p (1/ε)
  obtain ⟨N₃,B⟩ := eventual_power (sub_pos.mpr u) (8*C/θ)
  obtain ⟨q,n,pr⟩ := Nat.exists_infinite_primes (N+N₀+N₁+N₂+N₃)
  letI : Fact q.Prime := ⟨pr⟩
  let d := width b q
  obtain ⟨a,l,r,t,y⟩ := J q (by omega)
  obtain ⟨lo,hi,_⟩ := width_scale p u a r rfl t y
  obtain ⟨m,k⟩ := H q (by omega) d r t
  have v (X : Type) [AddCommGroup X] [DecidableEq X] (A : Finset X) (w : specification A q d) :
      violation A d θ ε C := by
    refine ⟨w.2.2.2.1,?_,w.2.2.1,?_⟩
    · rw [w.1,Nat.cast_mul,mul_comm ε,← div_le_iff₀ ep,div_eq_mul_one_div]
      exact (mul_le_mul_of_nonneg_left (L q (by omega)) (Nat.cast_nonneg d (α:=ℝ))).trans lo
    intro S sub dense
    have a1 := lower_transfer a r (by omega) tp tu l w sub dense
    have a2 := B q (by omega)
    have q1 : 1 < (q:ℝ) := by exact_mod_cast (by omega : 1 < q)
    have lp := Real.log_pos q1
    have e : 8*C*(Real.log q)^b ≤ θ*Real.log q := by
      rw [Real.rpow_sub lp,Real.rpow_one,div_le_div_iff₀ tp (by positivity)] at a2
      linarith
    have sm : 2*C*Real.sqrt A.card ≤ (θ/2)*d*Real.log q := by
      rw [w.1,Nat.cast_mul]
      change Real.sqrt ((d:ℝ)*q) ≤ 2*d*Real.log q^b at hi
      linarith only [mul_le_mul_of_nonneg_left hi cp.le,mul_le_mul_of_nonneg_left e
        (Nat.cast_nonneg d (α:=ℝ))]
    have mp : 0 < A.card := by rw [w.1];unfold d;positivity
    have z := lt_of_lt_of_le (show C*Real.sqrt A.card < 2*C*Real.sqrt A.card by
      linarith [show 0 < C*Real.sqrt A.card by positivity]) (sm.trans a1)
    refine ⟨z,?_⟩
    have fin := finite_words S A.card
    refine ⟨fin,?_⟩
    have included : (↑(sumset S A.card) : Set X) ⊆ {x | Word S A.card x} :=
      fun x hx => signed_inclusion _ _ x hx
    have bnd := Set.ncard_le_ncard included fin
    rw [Set.ncard_coe_finset] at bnd
    have card : 0 < (sumset S A.card).card := by
      by_contra! h
      rw [show (sumset S A.card).card=0 by omega,Nat.cast_zero,Real.log_zero] at z
      exact z.not_ge (by positivity)
    have g1 := Real.log_le_log (by exact_mod_cast card : 0 < ((sumset S A.card).card:ℝ))
      (Nat.cast_le.mpr bnd)
    exact z.trans_le g1
  obtain ⟨A,w⟩ := m
  refine ⟨q,d,pr,by omega,rfl,⟨A,w,v _ _ w⟩,?_⟩
  intro P hp h
  letI : Fact P.Prime := ⟨hp⟩
  obtain ⟨U,g⟩ := k P h
  exact ⟨U,g,v _ _ g⟩
end Coding
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.Coding.signed_inclusion
#print axioms Green27.Repair.Robust.Coding.explicit_failure
