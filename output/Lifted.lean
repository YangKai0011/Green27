import Boundary
set_option maxHeartbeats 1400000
namespace Green27.Repair.Extensions
open Finset Green27.Sparse Layers Filter CriticalSharp Divergence Additive Boundary
open Robust.Coding (specification lower_transfer integer_lifts)
open scoped Classical
noncomputable section
variable {G : Type} [AddCommGroup G] [DecidableEq G] {Q d j : ℕ} {A : Finset G}

theorem density (sp : specification A Q d) :
    (1/4000:ℝ)*(A.card:ℝ)^2 ≤ ((A.card.choose 2:ℕ):ℝ) - (restricted A).card := by
  have h (x) (hx : x ∈ A) : (1/1000:ℝ)*A.card ≤ ((A.filter (repeated A x)).card:ℝ) := by
    have t : (A.card:ℝ) ≤ 1000*((A.filter (repeated A x)).card:ℝ) := by exact_mod_cast sp.2.2.1 x hx
    linarith
  convert Endpoint.partner_deficit A h using 2
  norm_num

theorem lifted_upper :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
    ∀ (Q : ℕ), N ≤ Q → ∀ (G : Type) [AddCommGroup G] [DecidableEq G]
      (A : Finset G), specification A Q (CriticalSharp.width 1 Q) →
      Real.log ({x | Word A A.card x}.ncard:ℝ) ≤ C*Real.sqrt A.card ∧
      (∀ v : G, v ≠ 0 → ((Selected.freq A v).card:ℝ) ≤ 2*Real.sqrt A.card/Real.log A.card) ∧
      (∃ v : G, v ≠ 0 ∧ Real.sqrt A.card/(32*Real.log A.card) ≤ ((Selected.freq A v).card:ℝ)) := by
  obtain ⟨N,C,n2,cp,u⟩ := Endpoint.upper_n (δ:=1/1000) (K:=2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨M,H⟩ := CriticalSharp.width_large (b:=1) (by norm_num) le_rfl 2
  refine ⟨max M N,C,cp,?_⟩
  intro Q hn G _ _ A sp
  let w := CriticalSharp.width 1 Q
  obtain ⟨a,_,v,t,l⟩ := H Q (max_le_iff.mp hn).1
  obtain ⟨_,_,z,y,_⟩ := CriticalSharp.width_scale (b:=1) (by norm_num) le_rfl a v rfl t l
  rw [Real.rpow_one, ← Nat.cast_mul,← sp.1] at z y
  have b : N ≤ A.card := by rw [sp.1];exact (max_le_iff.mp hn).2.trans (Nat.le_mul_of_pos_left Q (by omega))
  have nn := n2.trans b
  have lp := Real.log_pos (show 1 < (A.card:ℝ) by exact_mod_cast (by omega : 1 < A.card))
  refine ⟨u _ A w b sp.2.2.2.1 ((le_div_iff₀ lp).mp y) ?_,?_,?_⟩
  · intro x hx
    have h : (A.card:ℝ) ≤ 1000*((A.filter (repeated A x)).card:ℝ) := by exact_mod_cast sp.2.2.1 x hx
    linarith
  · intro x hx
    exact (Nat.cast_le.mpr (sp.2.2.2.1 x hx)).trans y
  obtain ⟨x,hx,h⟩ := sp.2.2.2.2.1
  have g : (w:ℝ) ≤ 16*((Selected.freq A x).card:ℝ) := by exact_mod_cast h
  refine ⟨x,hx,?_⟩
  rw [show Real.sqrt A.card/(32*Real.log A.card) = (Real.sqrt A.card/(2*Real.log A.card))/16 by ring]
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<16)).mpr (z.trans (by rw [mul_comm];exact g))

theorem lifted_lower (θ : ℝ) (tp : 0 < θ) (tu : θ ≤ 1) :
    ∃ N : ℕ, ∀ (Q : ℕ), N ≤ Q → ∀ (G : Type) [AddCommGroup G] [DecidableEq G]
      (A : Finset G), specification A Q (CriticalSharp.width 1 Q) →
      ∀ S ⊆ A, θ*A.card ≤ (S.card:ℝ) →
        θ/4*Real.sqrt A.card ≤ Real.log ((sumset S A.card).card:ℝ) := by
  obtain ⟨M,H⟩ := CriticalSharp.width_large (b:=1) (by norm_num) le_rfl (2/θ)
  refine ⟨M,?_⟩
  intro Q hn G _ _ A sp S sub sz
  obtain ⟨a,l,v,t,h⟩ := H Q hn
  obtain ⟨_,z,_⟩ := CriticalSharp.width_scale (b:=1) (by norm_num) le_rfl a v rfl t h
  rw [Real.rpow_one, ← Nat.cast_mul,← sp.1] at z
  refine le_trans ?_ (lower_transfer a v (by omega) tp tu l sp sub sz)
  linarith only [mul_le_mul_of_nonneg_left z tp.le]

theorem fails {ω : ℕ → ℝ} (div : Tendsto ω atTop atTop) (θ : ℝ) (tp : 0 < θ)
    (tu : θ ≤ 1) (C : ℝ) (N : ℕ) :
    ∃ i Q d : ℕ, Q.Prime ∧ N ≤ Q ∧
      (∃ A : Finset ℤ, specification A Q d ∧ Breaks ω (i+1) d A ∧ C < minimum A θ) ∧
      ∀ p : ℕ, p.Prime → (4*(d*Q)*Q+1)^(d+2) < p →
        ∃ A : Finset (ZMod p), specification A Q d ∧ Breaks ω (i+1) d A ∧ C < minimum A θ := by
  obtain ⟨q,w,h⟩ := arbitrary_factor ω div
  obtain ⟨M,m⟩ := eventually_atTop.1 (eventual_lower (ω:=ω) tp tu C)
  let i := M+N
  obtain ⟨pr,t,_,a,b⟩ := h i
  have f (G : Type) [AddCommGroup G] [DecidableEq G] (s : Lifted ω (i+1) (q i) (w i) G) :
      ∃ A : Finset G, specification A (q i) (w i) ∧ Breaks ω (i+1) (w i) A ∧ C < minimum A θ := by
    obtain ⟨A,sp,br⟩ := s
    obtain ⟨S,sub,sz,e⟩ := (min_attained A tu).1
    refine ⟨A,sp,br,?_⟩
    rw [e]
    exact m i (by unfold i;omega) G _ A br S sub sz
  exact ⟨i,q i,w i,pr,(show N ≤ i+1 by unfold i;omega).trans t.2.1,f _ a,fun p prime cap => f _ (b p prime cap)⟩
end
end Green27.Repair.Extensions
#print axioms Green27.Repair.Extensions.lifted_upper
#print axioms Green27.Repair.Extensions.lifted_lower
#print axioms Green27.Repair.Extensions.density
#print axioms Green27.Repair.Extensions.fails
