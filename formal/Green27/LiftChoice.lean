import Green27.LiftTriple

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace RandomLift
open Layers
variable {Q : ℕ} [Fact Q.Prime] {I : Type} [DecidableEq I] [Fintype I]
variable {c : I → ZMod Q} {i j : I} {x y : ZMod Q}
theorem union_small :
    ∃ N : ℕ, ∀ Q : ℕ, N ≤ Q →
      (Q:ℝ)^3 * Real.exp (-((Q:ℝ)-1)/5000) < 1 := by
  obtain ⟨N,h⟩ := large_for (by norm_num : (0:ℝ)<1/2) 40000
  refine ⟨N,fun Q n => ?_⟩
  obtain ⟨p,k⟩ := h Q n
  have qp := p.pos
  have e := Real.log_le_rpow_div qp.le (show (0:ℝ)<1/2 by norm_num)
  rw [← Real.sqrt_eq_rpow] at e k
  rw [← Real.log_lt_log_iff (by positivity) (by norm_num),Real.log_mul (by positivity)
    (by positivity),Real.log_pow,Real.log_exp,Real.log_one]
  norm_num
  nlinarith [Real.sq_sqrt qp.le]

def enough (c : I → ZMod Q) (s : Site I Q → Bit) :=
  ∀ i j, i ≠ j → ∀ x, (Y c i j x).card ≤
    384*((Y c i j x).filter (fun y => wins c i j x y s)).card

theorem simultaneous (h : Admissible c) (d : Fintype.card I ≤ Q)
    (p : (Q:ℝ)^3 * Real.exp (-((Q:ℝ)-1)/5000) < 1) :
    ∃ s, enough c s := by
  let Ω := Site I Q → Bit
  let events := I × I × ZMod Q
  let F (e : events) := if e.1=e.2.1 then (∅ : Finset Ω) else
    univ.filter (fun s => 384*((Y c e.1 e.2.1 e.2.2).filter
      (fun y => wins c e.1 e.2.1 e.2.2 y s)).card < (Y c e.1 e.2.1 e.2.2).card)
  have u : (Fintype.card events:ℝ) ≤ (Q:ℝ)^3 := by
    unfold events;rw [Fintype.card_prod,Fintype.card_prod,ZMod.card]
    have z := Nat.mul_le_mul d (Nat.mul_le_mul_right Q d)
    rw [show (Q:ℝ)^3 = Q*(Q*(Q:ℝ)) by ring]
    exact_mod_cast z
  have a (e : events) : ((F e).card:ℝ) ≤
      Real.exp (-((Q:ℝ)-1)/5000)*Fintype.card Ω := by
    obtain ⟨i,j,x⟩ := e
    by_cases n : i=j
    · simp only [F,if_pos n,card_empty,Nat.cast_zero];positivity
    obtain ⟨T,sub,m,b⟩ := select h n x
    have t := failures (trials h n sub b) sub m
    have q : (↑(Y c i j x).card:ℝ)=Q-1 := by
      rw [Y,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,
        Nat.cast_sub (Fact.out : Q.Prime).pos,Nat.cast_one]
    rw [q] at t
    simp only [F,if_neg n]
    exact t
  have cap : ((univ.biUnion F).card:ℝ) < Fintype.card Ω := by
    refine lt_of_le_of_lt (Nat.cast_le.mpr card_biUnion_le) ?_
    rw [Nat.cast_sum]
    refine lt_of_le_of_lt (sum_le_sum (s:=univ) (fun i _ => a i)) ?_
    rw [sum_const,nsmul_eq_mul,card_univ,← mul_assoc]
    have m : 0 < (Fintype.card Ω:ℝ) := by exact_mod_cast Fintype.card_pos
    exact mul_lt_of_lt_one_left m (lt_of_le_of_lt (mul_le_mul_of_nonneg_right u
      (Real.exp_pos _).le) p)
  by_contra! z
  have e : (univ : Finset Ω) ⊆ univ.biUnion F := by
    intro s _
    have w := z s
    unfold enough at w
    push Not at w
    obtain ⟨i,j,n,x,m⟩ := w
    exact mem_biUnion.mpr ⟨(i,j,x),mem_univ _,by simp only [F,if_neg n];exact mem_filter.mpr ⟨mem_univ _,m⟩⟩
  exact cap.not_ge (Nat.cast_le.mpr ((card_univ.symm).le.trans (card_le_card e)))
end RandomLift
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.RandomLift.union_small
#print axioms Green27.Repair.Robust.RandomLift.simultaneous
