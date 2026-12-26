import Green27.RectBoxes

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
open Green27.Sparse.Field
variable {p n : ℕ} [Fact p.Prime] {K κ : ℝ}
theorem chord_eq (x y z : ZMod p) :
    ‖chi x z-chi y z‖ = ‖circle (phase (x-y) z)-1‖ := by
  have t : (chi (x-y) z-1)*chi y z = chi x z-chi y z := by
    rw [sub_mul,one_mul,chi_sym (x-y),chi_sym y,← chi_add,sub_add_cancel,chi_sym z x]
  rw [← t,norm_mul,norm_chi,mul_one]
  rfl

theorem chord_small (x y z : ZMod p) :
    ‖chi x z-chi y z‖ ≤ 8*|phase (x-y) z| := by
  rw [chord_eq,chord]
  have t := Real.abs_sin_le_abs (x:=Real.pi*phase (x-y) z)
  rw [abs_mul,abs_of_pos Real.pi_pos] at t
  nlinarith [Real.pi_lt_four,abs_nonneg (phase (x-y) z)]

theorem phase_small (x y z : ZMod p) (ne : x ≠ y) :
    4*|phase (x-y) z| ≤ ‖chi x z-chi y z‖ := by
  rw [chord_eq]
  exact chord_lower (bounded _ (sub_ne_zero.mpr ne) z)

theorem tolerance_n (a : Parameters) (l : 1 ≤ nV V) (u : nV V ≤ (n:ℝ)) :
    1/(n:ℝ) ≤ tolerance a (nV V) := by
  have p : 0 < nV V := by linarith
  have e := one_div_le_one_div_of_le p u
  refine e.trans ?_
  have q : (-1:ℝ) ≤ -a.Δ/4 := by linarith [a.ds,a.hs]
  simpa only [Real.rpow_neg_one,one_div,tolerance] using Real.rpow_le_rpow_of_exponent_le l q

namespace Rows
variable (T : Rows V E)
def Accurate (r : V → ZMod p) (F : E → ZMod p) (L : Marks p) :=
  ∀ e, L.contains (F e) ∧ r (T.l e)+r (T.r e)=r (T.u e)+r (T.v e)+F e

theorem family {r : V → ZMod p} {F : E → ZMod p} {L : Marks p}
    (h : T.Accurate r F L) (a : Parameters) (l : 1 ≤ nV V) (u : nV V ≤ (n:ℝ))
    {x y : ZMod p} (small : ∀ z, L.contains z → 8*|phase (x-y) z| ≤ 1/(n:ℝ)) :
    T.fits (fun e => chi y (F e)) (tolerance a (nV V)) (fun i => chi x (r i)) := by
  refine ⟨fun _ => norm_chi _ _,?_⟩
  intro e
  obtain ⟨m,t⟩ := h e
  rw [← chi_add,t,chi_add,chi_add]
  have q := (chord_small x y (F e)).trans ((small _ m).trans (tolerance_n a l u))
  rw [show chi x (r (T.u e))*chi x (r (T.v e))*chi x (F e) -
       chi y (F e)*chi x (r (T.u e))*chi x (r (T.v e)) =
       (chi x (F e)-chi y (F e))*chi x (r (T.u e))*chi x (r (T.v e)) by ring,
       norm_mul,norm_mul,norm_chi,norm_chi,mul_one,mul_one]
  exact q

def Simultaneous (D : Finset V) (r : V → ZMod p) (M : Marks p) (n : ℕ) (ε κ : ℝ) :=
  ∃ t : ZMod p, t≠0 ∧ (∀ i ∈ D, |phase t (r i)| ≤ ε) ∧
    ∀ z, M.contains z → |phase t z| ≤ (n:ℝ)^(-κ)

theorem recover {r : V → ZMod p} {F : E → ZMod p} {L M : Marks p}
    (h : T.Accurate r F L) (a : Parameters) (l : 1 ≤ nV V) (u : nV V ≤ (n:ℝ))
    {ε C : ℝ} (small : scale a (nV V) ≤ ε) (pack : T.Packs a C)
    {B : Finset (ZMod p)} (y : ZMod p) (hy : y ∈ B)
    (first : ∀ x ∈ B, ∀ z, L.contains z → 8*|phase (x-y) z| ≤ 1/(n:ℝ))
    (other : ∀ x ∈ B, ∀ w ∈ B, ∀ z, M.contains z → |phase (x-w) z| ≤ (n:ℝ)^(-κ))
    (no : ¬Simultaneous (T.sys.roots a.r (a.L V)) r M n ε κ) :
    (B.card:ℝ) ≤ Real.exp (C*Real.sqrt (nV V)) := by
  let map (x : ZMod p) (i : V) := chi x (r i)
  have e (x) (hx : x ∈ B) (w) (hw : w ∈ B) (ne : x≠w) :
      ∃ i ∈ T.sys.roots a.r (a.L V), scale a (nV V) ≤ ‖map x i-map w i‖ := by
    by_contra! b
    apply no
    refine ⟨x-w,sub_ne_zero.mpr ne,?_,other _ hx _ hw⟩
    intro i hi
    have k := b i hi
    unfold map at k
    linarith [phase_small x w (r i) ne,abs_nonneg (phase (x-w) (r i))]
  have inj : Set.InjOn map B := by
    intro x hx w hw eq
    by_contra ne
    obtain ⟨i,_,k⟩ := e _ hx _ hw ne
    rw [eq,sub_self,norm_zero] at k
    exact (Real.rpow_pos_of_pos (by linarith : 0 < nV V) (-a.Δ/8)).not_ge k
  have t := pack (fun j => chi y (F j)) (fun _ => norm_chi _ _) (↑(B.image map))
    (by
      intro v hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      exact T.family h a l u (first x hx))
    (by
      intro v hv z hz ne
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact e _ hx _ hw (fun g => ne (congrArg _ g)))
  simpa only [Set.ncard_coe_finset,card_image_of_injOn inj] using t.2
end Rows
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Rows.recover

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
open Green27.Sparse.Field
variable {p n : ℕ} [Fact p.Prime] {K κ : ℝ}
open Rows
def Approximation : Prop :=
  ∀ (d : Data) (μ : ℝ) (mp : 0 < μ) (K ε κ : ℝ), 0 < K → 0 < ε → 0 < κ →
  let a := d.chosen μ mp
  ∃ (N : ℕ) (C : ℝ), 0 < C ∧
    ∀ (n p : ℕ) [Fact p.Prime] (V E : Type) [Fintype V] [DecidableEq V] [Fintype E]
      (T : Rows V E), N ≤ Fintype.card V → Fintype.card V ≤ n →
      T.Bounds d → T.missing ≤ K*nV V^(2-μ) →
      ∀ (r : V → ZMod p) (F : E → ZMod p) (L M : Marks p),
        L.allowed n K → M.allowed n K → T.Accurate r F L →
        let D := T.sys.roots a.r (a.L V)
        ((univ \ D).card:ℝ) ≤ C*nV V^(1-μ/2) ∧
          (Real.log p ≤ C*Real.sqrt n ∨ Simultaneous D r M n ε κ)

theorem pick {I : Type} [Fintype I] [DecidableEq I] (f : ZMod p → I) :
    ∃ b : ZMod p, (p:ℝ) ≤ ((univ.filter fun x => f x=f b).card:ℝ)*Fintype.card I := by
  obtain ⟨b,h⟩ := Duality.pigeon (fun x => Fintype.equivFin I (f x))
  simp only [ZMod.card,EmbeddingLike.apply_eq_iff_eq] at h
  exact ⟨b,by exact_mod_cast h⟩

theorem simultaneous : Approximation := by
  intro d μ mp K ε κ kp ep t a
  obtain ⟨N,B,b,h⟩ := table_packing d μ mp K kp
  obtain ⟨j,v⟩ := low_scale a ep
  let A := fee (max K 1) κ
  have ap : 0 < A := fee_pos (by positivity) t
  let C := max (lossCost a K μ) (B+2*A)
  have lim : B+2*A ≤ C := le_max_right _ _
  refine ⟨2+N+j,C,by linarith,?_⟩
  intro n p hp V E _ _ _ T m u w z r F L M l k eq D
  obtain ⟨cap,pack⟩ := h V E T (by omega) w z
  have y : 1 ≤ nV V := by unfold nV;exact_mod_cast (by omega : 1 ≤ Fintype.card V)
  have x : nV V ≤ (n:ℝ) := Nat.cast_le.mpr u
  have n2 : 2 ≤ n := by omega
  refine ⟨cap.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)),?_⟩
  apply or_iff_not_imp_right.mpr
  intro no
  obtain ⟨I,i,f,c₁,h₁⟩ := boxes L n2 kp t l
  obtain ⟨J,g,q,c₂,h₂⟩ := boxes M n2 kp t k
  let key (t : ZMod p) := (f t,q t)
  obtain ⟨a₀,e⟩ := pick key
  let U := univ.filter fun j => key j=key a₀
  have z₀ : a₀ ∈ U := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have j₁ (i) (hi : i ∈ U) : f i = f a₀ := congrArg Prod.fst (mem_filter.mp hi).2
  have j₂ (i) (hi : i ∈ U) : q i = q a₀ := congrArg Prod.snd (mem_filter.mp hi).2
  obtain ⟨r₁,r₂⟩ := width_small n2 t
  have s := T.recover (M:=M) eq a y x (v _ (by omega)) pack a₀ z₀
    (fun _ ht z hz => (mul_le_mul_of_nonneg_left (h₁ _ _ (j₁ _ ht) z hz)
      (by norm_num : (0:ℝ) ≤ 8)).trans r₂)
    (fun _ ht _ hu z hz => (h₂ _ _ ((j₂ _ ht).trans (j₂ _ hu).symm) z hz).trans r₁) no
  haveI : Nonempty I := ⟨f a₀⟩
  haveI : Nonempty J := ⟨q a₀⟩
  have b₀ : (p:ℝ) ≤ Real.exp (B*Real.sqrt (nV V)) *
      ((Fintype.card I:ℝ)*Fintype.card J) := by
    rw [Fintype.card_prod,Nat.cast_mul] at e
    exact e.trans (mul_le_mul_of_nonneg_right s (by positivity))
  have j₀ := Real.log_le_log (show (0:ℝ)<p by exact_mod_cast hp.out.pos) b₀
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp] at j₀
  rw [Real.log_mul (by positivity) (by positivity)] at j₀
  unfold A at lim
  linarith only [j₀,c₁,c₂,mul_le_mul_of_nonneg_right lim (Real.sqrt_nonneg n),
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt x) b.le]
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.simultaneous
