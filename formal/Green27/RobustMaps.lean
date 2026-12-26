import Green27.RobustCyclic

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
open Selected Selected.Table Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G] {A : Finset G}
variable {δ σ K : ℝ} {R : ℕ}

theorem D_single [DecidableEq E] (F : Frame A E) (p : 0 < δ) (u : δ < 1/2)
    (a : 2 ≤ A.card) (r : 1 ≤ R)
    (d : F.minimum (δ*A.card/4)) (h : F.bounded R) :
    D F.sys (signs A E) 1 ≤ 48/δ*R := by
  have m : 0 < (A.card:ℝ) := by positivity
  have l : 1 ≤ (R:ℝ) := by exact_mod_cast r
  let b := (2+2*(R:ℝ))*(1/(δ*A.card/4))
  have k : nV A*(b*3^1) = (24+24*(R:ℝ))/δ := by
    unfold nV b;rw [Fintype.card_coe];field_simp;ring
  have y : 1 ≤ nV A*(b*3^1) := by rw [k,le_div_iff₀ p];linarith
  refine (D_cap F.sys (signs A E) (by unfold b;positivity) y (F.entry_cap
    (by positivity) d h)).trans ?_
  rw [k];field_simp;linarith

def MapTarget : Prop :=
  ∀ δ σ K : ℝ, 0 < δ → δ < 1/2 → 0 < σ → σ ≤ 1/2 → 1 ≤ K →
  ∃ (N : ℕ) (c C : ℝ), 0 < c ∧ 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G) (R : ℕ),
      N ≤ A.card → differences A R → (R:ℝ) ≤ K*(A.card:ℝ)^(1/2-σ) →
      (∀ x : A, δ*A.card ≤ (partners A x:ℝ)) →
      ∀ (Q : ℕ) [NeZero Q], 2 ≤ Q →
      Real.log ((maps A Q c).card:ℝ) ≤ C*Real.sqrt A.card +
        C*R*Real.log (2*A.card:ℝ)*Real.log (2*Q:ℝ)

theorem approx_maps : MapTarget := by
  intro δ σ K dp du sp su kp
  let a := param δ σ K dp du sp su kp
  obtain ⟨N,c,C,cp,cp',h⟩ := robust_packing a
  let B := C+C*(48/δ)
  refine ⟨max N 2,c*δ/8,B,by positivity,by unfold B;positivity,?_⟩
  intro G _ _ A R hn diff up sat Q _ q
  obtain ⟨n1,n2⟩ := max_le_iff.mp hn
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp n2
  have r : 1 ≤ R := by
    have m := card_pos.mpr (show (A.filter fun i => i-(x-y) ∈ A).Nonempty from
      ⟨x,mem_filter.mpr ⟨hx,by rw [sub_sub_cancel];exact hy⟩⟩)
    exact m.trans_le (diff _ (sub_ne_zero.mpr ne))
  obtain ⟨f,i,j⟩ := successors A
  have H : Links A f := ⟨i,j⟩
  have T : On A A f (chosen A) := ⟨H,Subset.rfl,inside H⟩
  let F := T.frame
  have den : F.minimum (δ*A.card/4) := by
    apply T.min_degree
    intro z hz
    have k := (sat ⟨z,hz⟩).trans (Nat.cast_le.mpr (degree_full H z hz))
    linarith [show 0 ≤ δ*(A.card:ℝ) by positivity]
  have b := T.bounded Subset.rfl diff
  have u : nV A = (A.card:ℝ) := by rw [nV,Fintype.card_coe]
  have m : 1 ≤ nV A := by rw [u];exact_mod_cast (show 1 ≤ A.card by omega)
  have l : F.sys.Spreading a.B a.σ a.τ a.r := F.spread dp kp sp su m u.le den b up
  let M := maps A Q (c*δ/8)
  let w := ones A (chosen A)
  let s := signs A (chosen A)
  have lift : ∀ z ∈ (↑(M.image encode) : Set (A → ℂ)), sparse F.sys s w (c/Real.log (nV A)) z := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    rw [u]
    exact error_transfer F T.additive dp cp n2 den hv
  have qq : 1 ≤ (Q:ℝ) := by exact_mod_cast (show 1 ≤ Q by omega)
  have hn' := h A (chosen A) F.sys (by simpa using n1) l (F.no_loss (by positivity) den)
    s w (1/Q) (by positivity) (one_div_le_one_div_of_le (by norm_num) qq |>.trans (by norm_num))
      _ lift (map_separated M)
  have z := hn'.2
  rw [Set.ncard_coe_finset,card_image_of_injOn (encode_inj.injOn),limit,u,
    show 2/(1/(Q:ℝ))=2*Q by simp [div_eq_mul_inv]] at z
  have q1 : 0 ≤ Real.log (2*Q:ℝ) := Real.log_nonneg (by linarith)
  have q2 : 0 ≤ Real.log (2*A.card:ℝ) := Real.log_nonneg (by linarith)
  refine z.trans (add_le_add (mul_le_mul_of_nonneg_right (by unfold B;exact le_add_of_nonneg_right (by positivity)) (Real.sqrt_nonneg _)) ?_)
  apply mul_le_mul_of_nonneg_right _ q1
  apply mul_le_mul_of_nonneg_right _ q2
  have y := mul_le_mul_of_nonneg_left (D_single F dp du n2 r den b) cp'.le
  change C*D F.sys (signs A (chosen A)) 1 ≤ _
  unfold B
  linarith only [y,show 0 ≤ C*R by positivity]
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.D_single
#print axioms Green27.Repair.Robust.approx_maps

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable {m b σ C d L ξ : ℝ}
theorem log_pair (p : 1 ≤ m) (s : 0 < σ) (bp : 0 < b)
    (q : 0 < ξ) (l : ξ ≤ 1) (e : m^(-b) ≤ ξ) :
    Real.log (2*m)*Real.log (2/ξ) ≤ ((1+2/σ)*(1+2*b/σ))*m^σ := by
  have mp : 0 < m := by linarith
  have one := Real.one_le_rpow p (show 0 ≤ σ/2 by linarith)
  have t := Real.log_le_rpow_div mp.le (show 0 < σ/2 by linarith)
  have y := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  have k := Real.log_le_log (by positivity) e
  rw [Real.log_rpow mp] at k
  have a : Real.log (2*m) ≤ (1+2/σ)*m^(σ/2) := by
    rw [Real.log_mul (by norm_num) mp.ne',show (1+2/σ)*m^(σ/2) =
      m^(σ/2)+m^(σ/2)/(σ/2) by ring]
    linarith
  have z : Real.log (2/ξ) ≤ (1+2*b/σ)*m^(σ/2) := by
    rw [Real.log_div (by norm_num) q.ne',show (1+2*b/σ)*m^(σ/2) =
      m^(σ/2)+b*(m^(σ/2)/(σ/2)) by ring]
    linarith [mul_le_mul_of_nonneg_left t bp.le]
  refine (mul_le_mul a z (Real.log_nonneg ((le_div_iff₀ q).mpr (by linarith))) (by positivity)).trans ?_
  rw [mul_mul_mul_comm,← Real.rpow_add mp,add_halves]

def polyCost (C L b σ : ℝ) := C + C*L*((1+2/σ)*(1+2*b/σ))
theorem polynomial (p : 1 ≤ m) (s : 0 < σ) (bp : 0 < b)
    (cp : 0 < C) (lp : 0 < L) (dp : 0 ≤ d)
    (a : d ≤ L*m^(1/2-σ)) (q : 0 < ξ) (l : ξ ≤ 1) (e : m^(-b) ≤ ξ) :
    limit C m d ξ ≤ polyCost C L b σ * Real.sqrt m := by
  have mp : 0 < m := by linarith
  have v := mul_le_mul a (log_pair p s bp q l e)
    (mul_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg ((le_div_iff₀ q).mpr (by linarith))))
    (by positivity)
  rw [mul_mul_mul_comm L,← Real.rpow_add mp,sub_add_cancel,← Real.sqrt_eq_rpow] at v
  unfold limit polyCost
  linarith only [mul_le_mul_of_nonneg_left v cp.le]

theorem poly_maps {G : Type} [AddCommGroup G] [DecidableEq G] {A : Finset G} {R Q : ℕ}
    [NeZero Q] (p : 1 ≤ (A.card:ℝ)) (s : 0 < σ) (bp : 0 < b)
    (cp : 0 < C) (lp : 0 < L)
    (a : (R:ℝ) ≤ L*(A.card:ℝ)^(1/2-σ)) (q : 2 ≤ Q) (e : (Q:ℝ) ≤ (A.card:ℝ)^b)
    {c : ℝ} (h : Real.log ((maps A Q c).card:ℝ) ≤ C*Real.sqrt A.card +
        C*R*Real.log (2*A.card:ℝ)*Real.log (2*Q:ℝ)) :
    Real.log ((maps A Q c).card:ℝ) ≤ polyCost C L b σ * Real.sqrt A.card := by
  have m : 0 < (A.card:ℝ) := by linarith
  have t : (1:ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have z := polynomial p s bp cp lp (Nat.cast_nonneg R) a
    (by positivity : 0 < 1/(Q:ℝ)) ((div_le_one (by positivity)).mpr t)
    (by rw [Real.rpow_neg m.le,← one_div];exact one_div_le_one_div_of_le (by positivity) e)
  unfold limit at z
  rw [show 2/(1/(Q:ℝ))=2*Q by simp [div_eq_mul_inv]] at z
  exact h.trans z

theorem D_spread (a : Parameters) (g : System V E) (s : Signs V E)
    (m : 1 ≤ nV V) (h : g.Spreading a.B a.σ a.τ a.r) :
    D g s a.r ≤ (3^a.r*a.B)*nV V^(1/2-a.σ) := by
  have k := a.hb
  have p : 0 < nV V := by linarith
  have e : nV V*(a.B*nV V^(-1/2-a.σ)*3^a.r) =
      (3^a.r*a.B)*nV V^(1/2-a.σ) := by
    rw [show (1/2:ℝ)-a.σ=1+(-1/2-a.σ) by ring, Real.rpow_add p,Real.rpow_one];ring
  refine (D_cap g s (by positivity) ?_ h.spread).trans e.le
  rw [e]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (by linarith)) (Real.one_le_rpow m (by linarith [a.hs]))
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.polynomial
#print axioms Green27.Repair.Robust.poly_maps
#print axioms Green27.Repair.Robust.D_spread
