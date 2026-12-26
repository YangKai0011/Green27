import Green27.FineLift

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
open Tab Module
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Geometry
def pulse (i : V) (a : ℤ) (j : V) : ℤ := if i=j then a else 0
def signInt (b : Bool) : ℤ := if b then -1 else 1
def row (g : System V E) (s : Signs V E) (x : V) (e : E) :=
  pulse x 1 - pulse (g.y x e) (signInt (s.y x e)) -
  pulse (g.u x e) (signInt (s.u x e)) - pulse (g.v x e) (signInt (s.v x e))
def includes (R : Set (V → ℤ)) (g : System V E) (s : Signs V E) :=
  ∀ x e, g.p x e ≠ 0 → row g s x e ∈ R
def ones (V E : Type) : Coeff V E := ⟨fun _ _ => 1,fun _ _ => norm_one⟩

theorem row_real {g : System V E} {s : Signs V E} {R : Set (V → ℤ)}
    (inc : includes R g s) : g.compatible (space R) := by
  intro f hf x e pe
  have y := hf _ (inc x e pe)
  have p (i : V) (a : ℤ) : ∑ j, (pulse i a j:ℝ)*f j = a*f i := by
    simp [pulse,ite_mul]
  simp only [row,Pi.sub_apply,Int.cast_sub,sub_mul,sum_sub_distrib,p,Int.cast_one,one_mul] at y
  have h (b : Bool) (t : ℝ) : |(signInt b:ℝ)*t| = |t| := by cases b <;> simp [signInt]
  rw [show f x = (signInt (s.y x e):ℝ)*f (g.y x e) +
    (signInt (s.u x e):ℝ)*f (g.u x e) + (signInt (s.v x e):ℝ)*f (g.v x e) by linarith only [y]]
  refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl |>.trans ?_)
  simp only [h,le_refl]

theorem row_exact {g : System V E} {s : Signs V E} {R : Set (V → ℤ)}
    (inc : includes R g s) {z} (hz : z ∈ solutions R) (x e) (pe : g.p x e ≠ 0) :
    z x = g.rhs s (ones V E) z x e := by
  have h := hz.2 _ (inc x e pe)
  have p (i : V) (a : ℤ) : ∏ j, z j ^ pulse i a j = z i ^ a := by
    simp [pulse,ite_pow,pow_ite]
  have t (b : Bool) (i) : z i ^ signInt b = sg b (z i) := by
    cases b <;> simp [signInt,sg,Complex.inv_eq_conj (hz.1 i)]
  have nn (b : Bool) (i) : sg b (z i) ≠ 0 := nz ((sg_norm _ _).trans (hz.1 _))
  simp only [row,Pi.sub_apply,zpow_sub₀ (nz (hz.1 _)),prod_div_distrib,p,zpow_one,t] at h
  rw [div_eq_iff (nn _ _),div_eq_iff (nn _ _),div_eq_iff (nn _ _)] at h
  simp only [System.rhs,ones,one_mul]
  exact h.trans (by ring)
end Geometry

open Tab Module
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Geometry
open System
theorem coarse {g : System V E} {s : Signs V E} {R : Set (V → ℤ)}
    (inc : includes R g s) {r l} {δ C : ℝ} (pk : g.Pack r l δ C)
    (small : nV V^(-δ/8) ≤ 1/16) :
    Cells (solutions R) (Real.exp (C*Real.sqrt (nV V))) (closeOn (g.roots r l)) := by
  let near (x y : V → ℂ) := ∀ i ∈ g.roots r l, ‖x i-y i‖ < 1/16
  apply net _ near (fun x y h i hi => by rw [norm_sub_rev];exact h i hi)
    (fun x i _ => by norm_num)
  · intro T ht sep
    have e (z) (hz : z ∈ T) :
        g.approximate s (ones V E) z ((1/16)/(16*(tests r l:ℝ))) := by
      refine ⟨(ht hz).1,fun x => ?_⟩
      rw [draw_eq]
      have t (j) : g.p x j * ‖z x - g.rhs s (ones V E) z x j‖ = 0 := by
        by_cases u : g.p x j = 0
        · simp [u]
        rw [← row_exact inc (ht hz) x j u,sub_self,norm_zero,mul_zero]
      simp only [t,sum_const_zero]
      positivity
    have h := pk (1/16) small (by norm_num) s (ones V E) T e (by
      intro z hz y hy ne
      have d := sep _ hz _ hy ne
      unfold near at d
      push Not at d
      exact d)
    simpa using h.2
  intro x y z a b i hi
  linarith [norm_sub_le_norm_sub_add_norm_sub (x i) (z i) (y i),a i hi,b i hi,
    norm_sub_rev (y i) (z i)]

theorem all_near {R : Set (V → ℤ)} {D : Finset V} {b : ℝ}
    (c : Cells (solutions R) b (closeOn D)) :
    Cells (solutions R) (b*20001^(univ \ D).card) (closeOn univ) := by
  apply c.refine (by positivity)
  intro t ht _ H
  let T := univ \ D
  let f (z : V → ℂ) (i : T) := argTurn (z i)
  have cap (z) (_ : z ∈ t) : ‖f z‖ ≤ 1/2 :=
    (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => (Real.norm_eq_abs _).le.trans
      (argTurn_bound _)
  have a := volume_net (by norm_num : (0:ℝ) < 1/40000) (by norm_num) f cap
  rw [finrank_pi,Fintype.card_coe,show ((1:ℝ)/2+1/40000)/(1/40000)=20001 by norm_num] at a
  obtain ⟨S,sz,cov,sub⟩ := a
  refine ⟨S,sz,cov,?_⟩
  intro u hu
  obtain ⟨ut,diam⟩ := sub u hu
  refine ⟨ut,?_⟩
  intro z hz y hy i _
  by_cases h : i ∈ D
  · exact H z (ut hz) y (ut hy) _ h
  let j : T := ⟨i,mem_sdiff.mpr ⟨mem_univ _,h⟩⟩
  have a1 := diam z hz y hy
  simp only [dist_eq_norm] at a1
  have d := (norm_le_pi_norm (f z-f y) j).trans a1
  rw [Real.norm_eq_abs] at d
  have k := chord_upper (s:=argTurn (z i)-argTurn (y i)) (d.trans (by norm_num))
  rw [circle_sub,argTurn_eq ((ht (ut hz)).1 _),argTurn_eq ((ht (ut hy)).1 _),
    div_sub_one (nz ((ht (ut hy)).1 _)),norm_div,(ht (ut hy)).1 _,div_one] at k
  exact k.trans (by norm_num)
end Geometry

open Tab Module
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Geometry
open System
theorem Cells.partition {X : Type} {S : Set X} {b : ℝ} {R : X → X → Prop}
    (c : Cells S b R) :
    ∃ n : ℕ, (n:ℝ) ≤ b ∧ ∃ f : S → Fin n, ∀ x y, f x = f y → R x.val y.val := by
  obtain ⟨T,sz,cov,sub⟩ := c
  have h (x : S) : ∃ t : T, x.val ∈ t.val := by
    obtain ⟨t,ht,a⟩ := cov _ x.property
    exact ⟨⟨t,ht⟩,a⟩
  choose u hu using h
  refine ⟨Fintype.card T,by simpa using sz,fun x => Fintype.equivFin T (u x),?_⟩
  intro x y e
  have eq := (Fintype.equivFin T).injective e
  have t := hu x
  rw [eq] at t
  exact (sub _ (u y).property).2 _ t _ (hu y)

def cost (C m : ℝ) (q d h : ℕ) := Real.exp (C*(Real.sqrt m + q)) * (C*h)^d

/-- The partition assertion of Theorem 10.1. -/
theorem fine_cover (a : Parameters) :
    ∃ (N : ℕ) (C : ℝ), 3 ≤ C ∧
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (g : System V E),
      N ≤ Fintype.card V → g.Spreading a.B a.σ a.τ a.r →
      ∀ (s : Signs V E) (R : Set (V → ℤ)), includes R g s → short R →
      ∀ h : ℕ, 1 ≤ h →
      Cells (solutions R)
        (cost C (nV V) (univ \ g.roots a.r (a.L V)).card (finrank ℝ (space R)) h)
        (fine R h) := by
  obtain ⟨n,_,_,c,_,_,cp,A⟩ := repair_tree a
  obtain ⟨k,H⟩ := large_for (show 0 < a.Δ/8 by have := a.dp;positivity) 16
  let C := max 3 (max c (Real.log 20001))
  have l : 3 ≤ C := le_max_left _ _
  refine ⟨max n k,C,l,?_⟩
  intro V E _ _ _ g hn sp s R inc p h hh
  obtain ⟨l₁,l₂⟩ := max_le_iff.mp hn
  obtain ⟨big,P⟩ := H _ l₂
  have eps : nV V^(-a.Δ/8) ≤ 1/16 := by
    rw [nV,neg_div,Real.rpow_neg big.pos.le,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) P
  have u := coarse inc (A V E g l₁ sp).2.2.2 eps
  have t := refine_lifts p (all_near u) h hh
  apply t.mono _ (fun _ _ => id)
  unfold cost
  apply mul_le_mul _ _ (by positivity) (Real.exp_pos _).le
  · let q := (univ \ g.roots a.r (a.L V)).card
    rw [show (20001:ℝ)^q = Real.exp (q * Real.log 20001) by
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num)],← Real.exp_add,mul_add]
    apply Real.exp_le_exp.mpr
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (Real.sqrt_nonneg _)
    rw [mul_comm (q:ℝ)]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (Nat.cast_nonneg _)
  exact pow_le_pow_left₀ (by positivity) (by
    have e : (1:ℝ) ≤ h := by exact_mod_cast hh
    nlinarith) _
end Geometry

end
end Green27.Repair
#print axioms Green27.Repair.Geometry.row_real
#print axioms Green27.Repair.Geometry.row_exact
#print axioms Green27.Repair.Geometry.coarse
#print axioms Green27.Repair.Geometry.all_near
#print axioms Green27.Repair.Geometry.Cells.partition
#print axioms Green27.Repair.Geometry.fine_cover
