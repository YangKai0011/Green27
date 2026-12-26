import Green27.LiftObstruction

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
theorem power_packing (a : Parameters) :
    ∃ (N : ℕ) (c : ℝ), 0 < c ∧ ∀ b : ℝ, 0 < b → ∃ C : ℝ, 0 < C ∧
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (g : System V E),
      N ≤ Fintype.card V → g.Spreading a.B a.σ a.τ a.r → (∀ i, g.loss i=0) →
      ∀ (s : Signs V E) (w : Coeff V E) (ξ : ℝ), nV V^(-b) ≤ ξ → ξ ≤ 1 →
      ∀ S : Set (V → ℂ), (∀ z ∈ S, sparse g s w (c/Real.log (nV V)) z) →
        separated S ξ → S.Finite ∧ Real.log (S.ncard:ℝ) ≤ C*Real.sqrt (nV V) := by
  obtain ⟨N,c,C,u,v,h⟩ := robust_packing a
  refine ⟨max 1 N,c,u,fun b p => ?_⟩
  have hp := a.hb
  have sp : 0 < a.σ := lt_of_le_of_lt a.ht a.gap
  refine ⟨polyCost C (3^a.r*a.B) b a.σ,by unfold polyCost;positivity,?_⟩
  intro V E _ _ _ g n s loss q w ξ e l S sat sep
  obtain ⟨m,k⟩ := max_le_iff.mp n
  have mp : 1 ≤ nV V := by unfold nV;exact_mod_cast m
  have t := lt_of_lt_of_le (Real.rpow_pos_of_pos (show 0 < nV V by linarith) _) e
  obtain ⟨f,y⟩ := h V E g k s loss q w ξ t l S sat sep
  exact ⟨f,y.trans (polynomial mp sp p v (by positivity) (zero_le_one.trans (D_lower g q a.r))
    (D_spread a g q mp s) t l e)⟩

theorem power_maps (δ σ K : ℝ) (dp : 0 < δ) (du : δ < 1/2)
    (sp : 0 < σ) (su : σ ≤ 1/2) (kp : 1 ≤ K) :
    ∃ (N : ℕ) (c : ℝ), 0 < c ∧ ∀ b : ℝ, 0 < b → ∃ C : ℝ, 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G) (R : ℕ),
      N ≤ A.card → Additive.differences A R → (R:ℝ) ≤ K*(A.card:ℝ)^(1/2-σ) →
      (∀ x : A, δ*A.card ≤ (partners A x:ℝ)) →
      ∀ (Q : ℕ) [NeZero Q], 2 ≤ Q → (Q:ℝ) ≤ (A.card:ℝ)^b →
      Real.log ((maps A Q c).card:ℝ) ≤ C*Real.sqrt A.card := by
  obtain ⟨N,c,C,u,v,h⟩ := approx_maps δ σ K dp du sp su kp
  refine ⟨max 1 N,c,u,fun b p => ⟨polyCost C K b σ,by unfold polyCost;positivity,?_⟩⟩
  intro G _ _ A R n d t sat Q _ q e
  obtain ⟨m,k⟩ := max_le_iff.mp n
  exact poly_maps (by exact_mod_cast m) sp p v (by linarith) t q e (h G A R k d t sat Q q)

open Coding
theorem large_examples {b θ ε C : ℝ} (p : 0 < b) (u : b < 1) (tp : 0 < θ)
    (tu : θ ≤ 1) (ep : 0 < ε) (cp : 0 < C) (N : ℕ) :
    ∃ (Q d P : ℕ) (A : Finset ℤ) (B : Finset (ZMod P)),
      Q.Prime ∧ P.Prime ∧ N ≤ A.card ∧ N ≤ B.card ∧ d=width b Q ∧
      specification A Q d ∧ specification B Q d ∧
      violation A d θ ε C ∧ violation B d θ ε C := by
  obtain ⟨J,j⟩ := width_large p u 1
  obtain ⟨Q,d,q,n,e,⟨A,g,y⟩,h⟩ := explicit_failure p u tp tu ep cp (max J N)
  obtain ⟨P,l,t⟩ := Nat.exists_infinite_primes ((4*(d*Q)*Q+1)^(d+2)+1)
  obtain ⟨B,k,w⟩ := h P t l
  have dd : 1 ≤ d := by rw [e];exact Nat.le_of_succ_le (j Q (max_le_iff.mp n).1).2.2.1
  have m : N ≤ d*Q := (max_le_iff.mp n).2.trans (by simpa using Nat.mul_le_mul_right Q dd)
  exact ⟨Q,d,P,A,B,q,t,by rwa [g.1],by rwa [k.1],e,g,k,y,w⟩
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.power_packing
#print axioms Green27.Repair.Robust.power_maps
#print axioms Green27.Repair.Robust.large_examples
