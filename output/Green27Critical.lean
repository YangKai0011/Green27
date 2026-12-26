import Green27NewChapters

set_option maxHeartbeats 1500000

/- CritHilbert -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab Geometry
open scoped Classical ComplexConjugate
noncomputable section
namespace Critical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
theorem half_log : (1:ℝ)/2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<(2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h;linarith
open Module
open scoped InnerProductSpace
abbrev H (V : Type) [Fintype V] := EuclideanSpace ℂ V
def vec (x : V → ℂ) : H V := WithLp.toLp 2 x
def sq (x : V → ℂ) := ∑ i, ‖x i‖^2
theorem vec_sq (x : V → ℂ) : ‖vec x‖^2 = sq x := EuclideanSpace.norm_sq_eq _
def near (t : ℝ) (x y : V → ℂ) := sq (x-y) ≤ t^2

def Pairs (A : H V →ₗ[ℂ] H V) (F : Finset (H V)) : Prop :=
  (∀ x ∈ F, ‖x‖=1 ∧ 1/32 ≤ ‖A x‖) ∧
  (∀ x ∈ F, ∀ y ∈ F, x ≠ y → ⟪x,y⟫_ℂ=0)

theorem trace_bound (A : H V →ₗ[ℂ] H V) (r : V → H V)
    (rows : ∀ i v, A v i = ⟪r i,v⟫_ℂ) (F : Finset (H V)) (h : Pairs A F) :
    (F.card:ℝ) ≤ 1024*∑ i, ‖r i‖^2 := by
  have o : Orthonormal ℂ (fun b : F => b.val) :=
    ⟨fun i => (h.1 _ i.property).1,fun i j ne => h.2 i i.property j j.property (fun t => ne (Subtype.ext t))⟩
  have b (i) : ∑ j : F, ‖A j i‖^2 ≤ ‖r i‖^2 := by
    have e (x : H V) : ‖⟪r i,x⟫_ℂ‖ = ‖⟪x,r i⟫_ℂ‖ := by rw [← inner_conj_symm, RCLike.norm_conj]
    simp_rw [rows,e]
    exact o.sum_inner_products_le (r i)
  have a := sum_le_sum (s:=univ) (fun i _ => b i)
  rw [sum_comm] at a
  have v (i : F) : 1/1024 ≤ ∑ j, ‖A i j‖^2 := by
    rw [← EuclideanSpace.norm_sq_eq]
    nlinarith [(h.1 _ i.property).2]
  have k := (sum_le_sum (s:=univ) (fun i _ => v i)).trans a
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at k
  linarith

theorem compress (A : H V →ₗ[ℂ] H V) (r : V → H V)
    (rows : ∀ i v, A v i = ⟪r i,v⟫_ℂ) :
    ∃ U : Submodule ℂ (H V), (finrank ℝ U : ℝ) ≤ 2048*∑ i, ‖r i‖^2 ∧
      ∀ v : H V, ∃ u : U, ‖A v-u.val‖ ≤ ‖v‖/16 := by
  let S := {n : ℕ | ∃ F : Finset (H V), F.card=n ∧ Pairs A F}
  have bd : BddAbove S := by
    refine ⟨⌊1024*∑ i, ‖r i‖^2⌋₊,?_⟩
    rintro _ ⟨F,rfl,h⟩
    exact Nat.le_floor (trace_bound A r rows F h)
  have sn : S.Nonempty := ⟨0,∅,rfl,by simp [Pairs]⟩
  obtain ⟨F,k,h⟩ := Nat.sSup_mem sn bd
  let W := Submodule.span ℂ (F : Set (H V))
  have small (v : H V) (q : v ∈ Wᗮ) : ‖A v‖ ≤ ‖v‖/32 := by
    by_contra! bad
    have vp : 0 < ‖v‖ := norm_pos_iff.mpr (fun e => by simp [e] at bad)
    let y := (‖v‖:ℂ)⁻¹ • v
    have n : ‖y‖ = 1 := by
      unfold y;rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos vp,inv_mul_cancel₀ vp.ne']
    have a : 1/32 ≤ ‖A y‖ := by
      unfold y
      rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos vp,le_inv_mul_iff₀ vp]
      linarith
    have orth (x) (hx : x ∈ F) : ⟪x,y⟫_ℂ=0 := by
      have t := (W.mem_orthogonal _).mp q x (Submodule.subset_span hx)
      unfold y;rw [inner_smul_right,t,mul_zero]
    have m : y ∉ F := by
      intro m
      have t := orth y m
      rw [inner_self_eq_norm_sq_to_K,n] at t
      norm_num at t
    have e : Pairs A (insert y F) := by
      constructor
      · intro i hi
        rcases mem_insert.mp hi with rfl|g
        · exact ⟨n,a⟩
        exact h.1 i g
      intro i hi j hj ne
      rcases mem_insert.mp hi with rfl|g <;> rcases mem_insert.mp hj with rfl|l
      · contradiction
      · exact inner_eq_zero_symm.mp (orth _ l)
      · exact orth _ g
      exact h.2 _ g _ l ne
    have p := le_csSup bd (show (insert y F).card ∈ S from ⟨_,rfl,e⟩)
    rw [card_insert_of_notMem m] at p
    omega
  refine ⟨W.map A,?_,?_⟩
  · have u : finrank ℂ W ≤ F.card := by simpa using finrank_span_le_card (R:=ℂ) (F:Set (H V))
    rw [← finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex,Nat.cast_mul,Nat.cast_ofNat]
    have a : (finrank ℂ (W.map A):ℝ) ≤ F.card := by exact_mod_cast (Submodule.finrank_map_le A W).trans u
    linarith [trace_bound A r rows F h]
  intro v
  have g : W.starProjection v ∈ W := by rw [Submodule.starProjection_apply];exact (W.orthogonalProjectionOnto v).property
  refine ⟨⟨_,W.starProjection v,g,rfl⟩,?_⟩
  have t := small _ (Submodule.sub_starProjection_mem_orthogonal (K:=W) v)
  rw [map_sub] at t
  change ‖A v-A (W.starProjection v)‖ ≤ _
  linarith [norm_sub_le v (W.starProjection v),W.norm_starProjection_apply_le v]
end Critical
end
end Green27.Repair
#print axioms Green27.Repair.Critical.trace_bound
#print axioms Green27.Repair.Critical.compress
end

/- CritLinear -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab Geometry
open scoped Classical ComplexConjugate
noncomputable section
namespace Critical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable (g : System V E)
variable {B d : ℝ}
def freq (x y : V) := (g.draw x).E (fun e => if g.y x e=y then 1 else 0)
structure Flat (B d : ℝ) : Prop where
  mp : 0 < nV V
  bp : 3 ≤ B
  dp : 0 ≤ d
  full : ∀ x, (g.draw x).mass=1
  spread : ∀ x y, freq g x y ≤ B/nV V
  entry : ∀ x y, g.matrix x y ≤ d
  degree : ∀ b x y, g.degree b x y ≤ d
  cols : ∀ y, ∑ x, g.matrix x y ≤ B
  pair : ∀ x y, g.global x y ≤ B/nV V

def Exact (z : V → ℂ) := UnitPhase z ∧ ∀ x e, g.p x e ≠ 0 →
  z x*z (g.y x e)=z (g.u x e)*z (g.v x e)

def action : H V →ₗ[ℂ] H V where
  toFun v := vec (fun i => ∑ e, (g.p i e:ℂ)*(v (g.u i e)+v (g.v i e)-v (g.y i e)))
  map_add' := by
    intro a b
    apply PiLp.ext;intro i
    change (∑ e, (g.p i e:ℂ)*((a (g.u i e)+b (g.u i e))+(a (g.v i e)+b (g.v i e))-
      (a (g.y i e)+b (g.y i e)))) = (∑ e, (g.p i e:ℂ)*(a (g.u i e)+a (g.v i e)-a (g.y i e)))+
      ∑ e, (g.p i e:ℂ)*(b (g.u i e)+b (g.v i e)-b (g.y i e))
    rw [← sum_add_distrib];exact sum_congr rfl fun _ _ => by ring
  map_smul' := by
    intro c a
    apply PiLp.ext;intro i
    change (∑ e, (g.p i e:ℂ)*(c*a (g.u i e)+c*a (g.v i e)-c*a (g.y i e))) =
      c*∑ e, (g.p i e:ℂ)*(a (g.u i e)+a (g.v i e)-a (g.y i e))
    rw [mul_sum];exact sum_congr rfl fun _ _ => by ring

open scoped InnerProductSpace
def coeff (i j : V) := action g (EuclideanSpace.single j 1) i
def rows (i : V) := vec (fun j => conj (coeff g i j))
theorem expansion (i : V) (v : H V) : action g v i = ⟪rows g i,v⟫_ℂ := by
  have t : ∑ j, v j • (EuclideanSpace.single j 1 : H V) = v := by
    apply PiLp.ext;intro k
    simp [EuclideanSpace.single,PiLp.single_apply,Pi.single_apply,apply_ite,ite_mul,mul_ite]
  have a := congrArg (fun u => action g u i) t
  rw [PiLp.inner_apply]
  simp only [rows,vec,RCLike.inner_apply,WithLp.ofLp_toLp,starRingEnd_apply,star_star]
  simpa [map_sum,coeff,mul_comm] using a.symm

theorem coeff_cap (i j) : ‖coeff g i j‖ ≤ g.matrix i j := by
  unfold coeff action matrix M
  simp only [LinearMap.coe_mk,AddHom.coe_mk,vec,WithLp.ofLp_toLp,draw_eq]
  refine (norm_sum_le _ _).trans (sum_le_sum fun e _ => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (g.nonneg i e)]
  apply mul_le_mul_of_nonneg_left _ (g.nonneg _ _)
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp [EuclideanSpace.single,PiLp.single_apply,Pi.single_apply,apply_ite norm,eq_comm,add_comm,add_left_comm,add_assoc]

theorem hs (f : Flat g B d) : ∑ i, ‖rows g i‖^2 ≤ nV V * (3*d) := by
  have t (i) : ‖rows g i‖^2 ≤ 3*d := by
    rw [rows,vec_sq,sq]
    have k (j) : ‖conj (coeff g i j)‖^2 ≤ g.matrix i j * d := by
      rw [Complex.norm_conj,pow_two]
      have e := coeff_cap g i j
      exact mul_le_mul e (e.trans (f.entry i j)) (norm_nonneg _) ((norm_nonneg _).trans e)
    refine (sum_le_sum (s:=univ) (fun j _ => k j)).trans ?_
    rw [← sum_mul]
    have c := g.M_cap (f:=fun _ => 1) zero_le_one (fun _ => le_rfl) i
    rw [← g.apply_matrix] at c
    simp only [mul_one] at c
    exact mul_le_mul_of_nonneg_right c f.dp
  simpa only [sum_const,card_univ,nsmul_eq_mul,nV] using sum_le_sum (s:=univ) fun i _ => t i
end Critical
end
end Green27.Repair
#print axioms Green27.Repair.Critical.expansion
#print axioms Green27.Repair.Critical.hs

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab Geometry
open scoped Classical ComplexConjugate
noncomputable section
namespace Critical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable (g : System V E)
variable {B d : ℝ}
theorem P_cap (f : Flat g B d) {v : V → ℝ} (p : ∀ x, 0 ≤ v x) (i) :
    g.P v i ≤ B/nV V*∑ j, v j := by
  have a : ∑ j, freq g i j*v j = g.P v i := by
    simp only [freq,P,draw_eq,sum_mul]
    rw [sum_comm]
    simp [mul_ite,ite_mul]
  rw [← a,mul_sum]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (f.spread i j) (p _)

theorem swap (f : V → V → V → E → ℝ) :
    (∑ a, ∑ b, ∑ i, ∑ e, f a b i e) = ∑ i, ∑ e, ∑ a, ∑ b, f a b i e := by
  simpa only [Fintype.sum_prod_type] using
    (sum_comm (s:=(univ : Finset (V × V))) (t:=(univ : Finset (V × E)))
      (f:=fun a b => f a.1 a.2 b.1 b.2))

theorem output_bound (f : Flat g B d) {v : V → ℝ} (p : ∀ x, 0 ≤ v x) :
    ∑ i, (g.draw i).E (fun e => v (g.u i e)*v (g.v i e)) ≤ B/nV V*(∑ j, v j)^2 := by
  have q (i j : V) : v i*v j ≤ ∑ a, ∑ b, pairTest a b i j*(v a*v b) := by
    have z (a b : V) := mul_nonneg (pair_nn a b i j) (mul_nonneg (p a) (p b))
    refine le_trans ?_ (single_le_sum (f:=fun a => ∑ b, pairTest a b i j*(v a*v b))
      (fun a _ => sum_nonneg fun b _ => z a b) (mem_univ i))
    refine le_trans ?_ (single_le_sum (f:=fun b => pairTest i b i j*(v i*v b))
      (fun b _ => z i b) (mem_univ j))
    simp [pairTest]
  rw [pow_two,sum_mul_sum,mul_sum]
  refine le_trans ?_ (sum_le_sum (s:=univ) fun a _ => show
    ∑ b, g.global a b*(v a*v b) ≤ B/nV V*∑ b, v a*v b by
      rw [mul_sum]
      exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (f.pair a b) (mul_nonneg (p _) (p _)))
  simp only [global,graph,if_true,draw_eq,sum_mul]
  rw [show (∑ a, ∑ b, ∑ i, ∑ e, g.p i e*pairTest a b (g.u i e) (g.v i e)*(v a*v b)) =
    ∑ i, ∑ e, ∑ a, ∑ b, g.p i e*pairTest a b (g.u i e) (g.v i e)*(v a*v b) from
      swap (fun a b i e => g.p i e*pairTest a b (g.u i e) (g.v i e)*(v a*v b))]
  apply sum_le_sum; intro i _
  apply sum_le_sum; intro e _
  simp only [mul_assoc,← mul_sum]
  exact mul_le_mul_of_nonneg_left (q _ _) (g.nonneg _ _)

theorem jensen (x : V) (v : E → ℂ) :
    ‖∑ j, (g.p x j:ℂ)*v j‖^2 ≤ (g.draw x).E (fun j => ‖v j‖^2) := by
  let r := ∑ j, g.p x j*‖v j‖
  have b : ‖∑ j, (g.p x j:ℂ)*v j‖ ≤ r := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (g.nonneg _ _)]
  refine (pow_le_pow_left₀ (norm_nonneg _) b 2).trans ?_
  have q (j) : 2*r*(g.p x j*‖v j‖) ≤ r^2*g.p x j+g.p x j*‖v j‖^2 := by
    linarith only [mul_nonneg (g.nonneg x j) (sq_nonneg (r-‖v j‖))]
  have a := sum_le_sum (s:=univ) (fun j _ => q j)
  rw [← mul_sum,sum_add_distrib,← mul_sum] at a
  change 2*r*r ≤ _ at a
  rw [draw_eq]
  linarith only [a,mul_le_mul_of_nonneg_left (g.bound x) (sq_nonneg r)]
end Critical
end
end Green27.Repair
#print axioms Green27.Repair.Critical.P_cap
#print axioms Green27.Repair.Critical.output_bound
#print axioms Green27.Repair.Critical.jensen
end

/- CritTaylor -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab Geometry
open scoped Classical ComplexConjugate
noncomputable section
namespace Critical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable (g : System V E)
variable {B d : ℝ}

def shift (z y : V → ℂ) (i : V) := z i/y i-1
theorem shifted {z y : V → ℂ} (a : Exact g z) (b : Exact g y) (i j) (h : g.p i j ≠ 0) :
    let v := shift z y
    v i-(v (g.u i j)+v (g.v i j)-v (g.y i j)) =
      v (g.u i j)*v (g.v i j)-v i*v (g.y i j) := by
  have t : z i/y i * (z (g.y i j)/y (g.y i j)) =
      z (g.u i j)/y (g.u i j) * (z (g.v i j)/y (g.v i j)) := by
    rw [← mul_div_mul_comm,← mul_div_mul_comm,a.2 _ _ h,b.2 _ _ h]
  simp only [shift]
  linear_combination t

theorem norm_shift {y : V → ℂ} (p : UnitPhase y) (x z : V → ℂ) :
    ‖vec (shift x y)-vec (shift z y)‖^2 = sq (x-z) := by
  rw [EuclideanSpace.norm_sq_eq,sq]
  apply sum_congr rfl
  intro i _
  change ‖x i/y i-1-(z i/y i-1)‖^2 = ‖x i-z i‖^2
  rw [sub_sub_sub_cancel_right,← sub_div,norm_div,p i,div_one]

theorem at_zero {y : V → ℂ} (p : UnitPhase y) (x : V → ℂ) :
    ‖vec (shift x y)‖^2 = sq (x-y) := by
  have t : vec (shift y y)=0 := by
    apply PiLp.ext; intro i; change y i/y i-1=0;rw [div_self (nz (p _)),sub_self]
  simpa only [t,sub_zero] using norm_shift p x y

theorem taylor (f : Flat g B d) {z y} (a : Exact g z) (b : Exact g y) :
    let v := vec (shift z y)
    ‖v-action g v‖^2 ≤ 4*(B/nV V)*(‖v‖^2)^2 := by
  intro v
  let u i := ‖v i‖^2
  have up (i) : 0 ≤ u i := sq_nonneg _
  have per (x) : ‖v x-action g v x‖^2 ≤
      2*((g.draw x).E fun e => u (g.u x e)*u (g.v x e)) + 2*u x*g.P u x := by
    let t (j) := v (g.u x j)*v (g.v x j)-v x*v (g.y x j)
    have eq : v x-action g v x = ∑ j, (g.p x j:ℂ)*t j := by
      have m : ∑ j, (g.p x j:ℂ) = 1 := by
        have k := f.full x
        rw [Law.mass,draw_eq] at k
        simp only [mul_one] at k
        exact_mod_cast k
      have q := congrArg (fun s : ℂ => s*v x) m
      simp only [sum_mul,one_mul] at q
      change v x-(∑ e, (g.p x e:ℂ)*(v (g.u x e)+v (g.v x e)-v (g.y x e))) = _
      conv_lhs => lhs;rw [← q]
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      by_cases h : g.p x j=0
      · simp [h]
      rw [← mul_sub];exact congrArg _ (shifted g a b _ _ h)
    rw [eq]
    refine (jensen g x t).trans ?_
    rw [P,← Law.scale,← Law.scale,← Law.add]
    apply Law.mono
    intro j
    unfold t u
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    rw [norm_mul,norm_mul]
    nlinarith [sq_nonneg (‖v (g.u x j)‖*‖v (g.v x j)‖-‖v x‖*‖v (g.y x j)‖)]
  have q := sum_le_sum (s:=univ) (fun i _ => per i)
  rw [sum_add_distrib,← mul_sum] at q
  have u1 := output_bound g f up
  have u2 := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (P_cap g f up i)
    (show 0 ≤ 2*u i by linarith [up i])
  rw [← sum_mul,← mul_sum] at u2
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  refine q.trans ?_
  change _ ≤ 4*(B/nV V)*(∑ i, u i)^2
  linarith only [u1,u2]
end Critical
end
end Green27.Repair
#print axioms Green27.Repair.Critical.taylor

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab Geometry
open scoped Classical ComplexConjugate
noncomputable section
namespace Critical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable (g : System V E)
variable {B d : ℝ}
theorem halve (f : Flat g B d) {S : Set (V → ℂ)} (sat : ∀ z ∈ S, Exact g z)
    {t : ℝ} (tp : 0 < t) (sm : 4096*B*t^2 ≤ nV V)
    (ne : S.Nonempty) (close : ∀ z ∈ S, ∀ y ∈ S, near t z y) :
    Cells S (Real.exp (200000*nV V*d)) (near (t/2)) := by
  obtain ⟨U,h,r⟩ := compress (action g) (rows g) (expansion g)
  obtain ⟨b,bh⟩ := ne
  let v z := vec (shift z b)
  choose u p using fun z => r (v z)
  have cap (z) (hz : z ∈ S) : ‖v z‖ ≤ t := by
    have a : ‖v z‖^2 ≤ t^2 := (at_zero (sat _ bh).1 z).le.trans (close _ hz _ bh)
    nlinarith
  have e (z) (hz : z ∈ S) : ‖v z-(u z).val‖ ≤ t/8 := by
    have k := taylor g f (sat _ hz) (sat _ bh)
    change ‖v z-action g (v z)‖^2 ≤ _ at k
    have m := f.mp
    have Bp := f.bp
    have a : ‖v z-action g (v z)‖^2 ≤ (t/16)^2 := by
      refine k.trans ?_
      have q := pow_le_pow_left₀ (norm_nonneg _) (cap _ hz) 2
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) q 2)
        (show 0 ≤ 4*(B/nV V) by positivity)).trans ?_
      field_simp
      linarith only [sm,m]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (action g (v z)) _).trans ?_
    nlinarith [p z,cap z hz]
  have k (z) (hz : z ∈ S) : ‖u z‖ ≤ 2*t := by
    rw [Submodule.coe_norm]
    have a := norm_sub_le (v z) (v z-(u z).val)
    rw [sub_sub_cancel] at a
    linarith [cap z hz,e z hz]
  have cell := volume_net (by positivity : 0 < t/16) (by positivity) u k
  obtain ⟨T,c,cov,sub⟩ := cell
  refine ⟨T,c.trans ?_,cov,?_⟩
  · rw [show (2*t+t/16)/(t/16)=(33:ℝ) by field_simp;ring]
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_pow]
    have q := Real.log_le_sub_one_of_pos (show (0:ℝ)<33 by norm_num)
    have l := hs g f
    have m := mul_nonneg f.mp.le f.dp
    linarith only [m,h,l,mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (Module.finrank ℝ U) (α:=ℝ))]
  intro Z hZ
  obtain ⟨l,bound⟩ := sub Z hZ
  refine ⟨l,fun x hx y hy => ?_⟩
  have w : ‖(u x).val-(u y).val‖ ≤ 4*(t/16) := by
    have a := bound x hx y hy
    simp only [dist_eq_norm,Submodule.coe_norm] at a
    exact a
  unfold near
  rw [← norm_shift (sat _ bh).1]
  apply pow_le_pow_left₀ (norm_nonneg _)
  change ‖v x-v y‖ ≤ _
  have a := e y (l hy)
  rw [norm_sub_rev] at a
  linarith only [a,w,e x (l hx),norm_sub_le_norm_sub_add_norm_sub (v x) (u x).val (v y),
    norm_sub_le_norm_sub_add_norm_sub (u x).val (u y).val (v y)]
end Critical
end
end Green27.Repair
#print axioms Green27.Repair.Critical.halve
end

/- CritDouble -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab Geometry
open scoped Classical ComplexConjugate
noncomputable section
namespace Critical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable (g : System V E)
variable {B d : ℝ}

structure Painted (color : V → Bool) : Prop where
  next : ∀ i j, color (g.y i j) = !(color i)
  fst : ∀ i j, color (g.u i j) = color i
  snd : ∀ i j, color (g.v i j) = color i

def dup : System (V × Bool) E where
  y x e := (g.y x.1 e,!x.2)
  u x e := (g.u x.1 e,x.2)
  v x e := (g.v x.1 e,x.2)
  p x e := g.p x.1 e
  nonneg _ _ := g.nonneg _ _
  bound _ := g.bound _
  distinct := by
    intro x j h
    obtain ⟨a,b,c,d,e,f⟩ := g.distinct x.1 j h
    exact ⟨fun q => a (congrArg Prod.fst q),fun q => b (congrArg Prod.fst q),
      fun q => c (congrArg Prod.fst q),fun q => d (congrArg Prod.fst q),
      fun q => e (congrArg Prod.fst q),fun q => f (congrArg Prod.fst q)⟩

theorem painted : Painted (dup g) Prod.snd :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

def twice (z : V → ℂ) (i : V × Bool) := z i.1
theorem exact_twice {z} (h : Exact g z) : Exact (dup g) (twice z) :=
  ⟨fun i => h.1 i.1,fun i e => h.2 i.1 e⟩
theorem twice_size : nV (V × Bool) = 2*nV V := by simp [nV,Fintype.card_prod,mul_comm]
theorem matrix_dup (x z : V) (a b : Bool) :
    (dup g).matrix (x,a) (z,b) ≤ g.matrix x z := by
  apply (g.draw x).mono
  intro e
  simp only [dup,Prod.mk.injEq]
  split_ifs <;> norm_num <;> grind

theorem flat_dup (f : Flat g B d) : Flat (dup g) (4*B) (2*d) := by
  have p := f.mp
  have u := f.bp
  have z := f.dp
  have k : 4*B/nV (V × Bool)=2*(B/nV V) := by rw [twice_size];ring
  refine ⟨by rw [twice_size];positivity,by linarith,by positivity,
    fun i => f.full i.1,?_,?_,?_,?_,?_⟩
  · rintro ⟨i,a⟩ ⟨j,b⟩
    rw [k]
    refine le_trans ?_ ((f.spread i j).trans (by linarith [show 0 ≤ B/nV V by positivity]))
    apply (g.draw i).mono
    intro e
    simp only [dup,Prod.mk.injEq]
    split_ifs <;> norm_num <;> grind
  · rintro ⟨i,a⟩ ⟨j,b⟩;exact (matrix_dup g _ _ _ _).trans ((f.entry _ _).trans (by linarith))
  · rintro b ⟨i,a⟩ ⟨j,t⟩
    cases b with
    | true =>
      refine le_trans ?_ ((f.degree true i j).trans (by linarith))
      apply (g.draw i).mono
      intro e
      simp only [dup,Prod.mk.injEq]
      split_ifs <;> norm_num <;> grind
    | false =>
      simp only [degree,graph,if_false,Bool.false_eq_true,Fintype.sum_prod_type]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (f.degree false i j) (by norm_num : (0:ℝ) ≤ 2))
      simp only [degree,graph,if_false,Bool.false_eq_true,mul_sum]
      apply sum_le_sum; intro x _
      rw [show (2:ℝ)=↑(Fintype.card Bool) by simp,← nsmul_eq_mul,← card_univ,← sum_const]
      apply sum_le_sum;intro y _
      apply (g.draw x).mono
      intro e
      simp only [dup,Prod.mk.injEq]
      split_ifs <;> norm_num <;> grind
  · rintro ⟨j,b⟩
    rw [Fintype.sum_prod_type]
    refine le_trans ?_ (show 2*(∑ i, g.matrix i j) ≤ 4*B by linarith [f.cols j])
    rw [mul_sum]
    apply sum_le_sum;intro i _
    simpa using sum_le_sum (s:=univ) (fun a _ => matrix_dup g i j a b)
  rintro ⟨i,a⟩ ⟨j,b⟩
  rw [k,global,Fintype.sum_prod_type]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (f.pair i j) (by norm_num : (0:ℝ) ≤ 2))
  rw [global,mul_sum]
  apply sum_le_sum;intro x _
  rw [show (2:ℝ)=↑(Fintype.card Bool) by simp,← nsmul_eq_mul,← card_univ,← sum_const]
  apply sum_le_sum;intro y _
  apply (g.draw x).mono
  intro e
  simp only [dup,pairTest,Prod.mk.injEq]
  split_ifs <;> norm_num <;> grind
end Critical
end
end Green27.Repair
#print axioms Green27.Repair.Critical.flat_dup
end

/- CritWeights -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab Geometry
open scoped Classical ComplexConjugate
noncomputable section
namespace Critical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable (g : System V E)
variable {B d : ℝ}
theorem weights (f : Flat g B d) (b x) :
    Weights (g.W B b x) ∧
    (∀ i, ∑ j, g.W B b x i j ≤ 2*nV V*d/B) ∧
    (∑ i, ∑ j, g.W B b x i j ≤ 4*nV V) := by
  have p := f.mp
  have bp := f.bp
  have hp : 0 ≤ nV V/B := by positivity
  have h (i j) : g.graph b x (pairTest i j) ≤ g.global i j := by
    unfold global
    cases b
    · unfold graph
      simp only [Bool.false_eq_true,if_false,if_true]
      apply sum_le_sum
      intro a _
      apply Law.mono
      intro t
      split
      · exact le_rfl
      exact pair_nn _ _ _ _
    exact single_le_sum (f:=fun k => g.graph true k (pairTest i j))
      (fun k _ => g.graph_nn (pair_nn i j) _ _) (mem_univ x)
  refine ⟨⟨fun i j => mul_nonneg hp (g.graph_nn (pair_nn i j) _ _),
    fun i j => (mul_le_mul_of_nonneg_left ((h i j).trans (f.pair i j)) hp).trans
      (le_of_eq (by field_simp)),g.W_sym _ _ _,g.W_diag _ _ _⟩,?_,?_⟩
  · intro i
    unfold W
    rw [← mul_sum]
    have k := (g.leaf_weight b x i).trans (mul_le_mul_of_nonneg_left (f.degree b x i) (by norm_num))
    exact (mul_le_mul_of_nonneg_left k hp).trans (le_of_eq (by ring))
  unfold W
  simp only [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (g.all_edge (by linarith : 1 ≤ B) f.cols b x) hp).trans
    (le_of_eq (by field_simp))

theorem echo_cap (f : Flat g B d) (b x) :
    ∑ i, g.echo (g.W B b x) i ≤ 4*B := by
  let W := g.W B b x
  have z := weights g f b x
  have pos := f.mp
  have np (i j) : 0 ≤ W i j := z.1.pos i j
  let F := fun i j c d => W i j*pairTest i j c d
  have e (c d) : W c d ≤ ∑ i, ∑ j, F i j c d := by
    have h (i j) : 0 ≤ F i j c d := mul_nonneg (np i j) (pair_nn i j c d)
    refine le_trans ?_ (single_le_sum (f:=fun i => ∑ j, F i j c d)
      (fun _ _ => sum_nonneg fun _ _ => h _ _) (mem_univ c))
    refine le_trans ?_ (single_le_sum (f:=fun j => F c j c d) (fun _ _ => h _ _) (mem_univ d))
    simp [F,pairTest]
  refine (sum_le_sum (s:=univ) (fun i _ => g.graph_mono e true i)).trans ?_
  have eq (y : V) : g.graph true y (fun c d => ∑ i, ∑ j, F i j c d) =
      ∑ i, ∑ j, W i j*g.graph true y (pairTest i j) := by
    rw [g.graph_sum true y univ (fun i c d => ∑ j, F i j c d)]
    apply sum_congr rfl
    intro i _
    rw [g.graph_sum true y univ (F i)]
    apply sum_congr rfl
    intro j _
    exact g.graph_scale _ _ _ _
  simp_rw [eq]
  rw [sum_comm]
  have eq' : 4*B=4*nV V*(B/nV V) := by field_simp
  rw [eq']
  apply le_trans _ (mul_le_mul_of_nonneg_right z.2.2 (by have := f.bp; positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro j _
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (f.pair i j) (np _ _)

theorem span_cap (f : Flat g B d) (b x) (T : Finset V) :
    nV V*g.span b x T ≤ B*area (g.W B b x) T := by
  have p : 0 < B := by linarith [f.bp]
  have pos := f.mp
  have e (i j : V) : inside T i j ≤ ∑ u ∈ T, ∑ v ∈ T, pairTest u v i j := by
    unfold inside
    split
    · rename_i h
      refine le_trans ?_ (single_le_sum (f:=fun a => ∑ b ∈ T, pairTest a b i j)
        (fun _ _ => sum_nonneg fun _ _ => pair_nn _ _ _ _) h.1)
      exact (show 1 ≤ pairTest i j i j by simp [pairTest]).trans
        (single_le_sum (f:=fun b => pairTest i b i j) (fun _ _ => pair_nn _ _ _ _) h.2)
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => pair_nn _ _ _ _
  refine (mul_le_mul_of_nonneg_left (g.graph_mono e b x) pos.le).trans ?_
  simp_rw [g.graph_sum b x T (fun u i j => ∑ v ∈ T, pairTest u v i j),
      g.graph_sum b x T (fun v i j => pairTest _ v i j)]
  unfold area loadAt W
  simp only [← mul_sum]
  exact le_of_eq (by field_simp)

def shade (c : V → Bool) (b : Bool) (x : V) := if b then c x else !(c x)
theorem silent {c : V → Bool} (h : Painted g c) (b x) {i} (n : c i ≠ shade c b x) (j) :
    g.W B b x i j = 0 := by
  have l (a : V) (t) (z : c a ≠ c i) : pairTest i j (g.u a t) (g.v a t)=0 := by
    have u : g.u a t ≠ i := fun e => z ((h.fst _ _).symm.trans (congrArg c e))
    have v : g.v a t ≠ i := fun e => z ((h.snd _ _).symm.trans (congrArg c e))
    simp [pairTest,u,v]
  unfold W
  apply mul_eq_zero_of_right
  cases b
  · unfold graph
    simp only [Bool.false_eq_true,if_false]
    apply sum_eq_zero
    intro a _
    rw [draw_eq]
    apply sum_eq_zero
    intro t _
    split
    · rename_i eq
      have e := h.next a t
      rw [eq] at e
      have z : c a ≠ c i := by
        unfold shade at n
        simp only [Bool.false_eq_true,if_false,e,Bool.not_not] at n
        exact n.symm
      rw [l a t z,mul_zero]
    rw [mul_zero]
  change (g.draw x).E (fun t => pairTest i j (g.u x t) (g.v x t)) = 0
  simp_rw [l x _ (show c x ≠ c i from Ne.symm n)]
  exact (g.draw x).zero
end Critical
end
end Green27.Repair
#print axioms Green27.Repair.Critical.weights
#print axioms Green27.Repair.Critical.echo_cap
#print axioms Green27.Repair.Critical.span_cap
#print axioms Green27.Repair.Critical.silent
end

/- CritDrift -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab Geometry
open scoped Classical ComplexConjugate
noncomputable section
namespace Critical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable (g : System V E)
variable {B d : ℝ}
def toll (B d r : ℝ) (N : ℕ) (m : ℝ) :=
  r^2*(B/m*(4*B+((N:ℝ)+1)*(2*m*d)))

variable {b : Bool} {x : V} {F : Finset V → ℝ} {r : ℝ} {N : ℕ}
def push (F : Finset V → ℝ) (r : ℝ) (S : Finset V) (i : V) :=
  (g.draw i).E fun j => r^F (insert (g.u i j) (insert (g.v i j) S))

theorem drift (f : Flat g B d) (test : Test (g.W B b x) F)
    (rp : 1 ≤ r) {S : Finset V} (cap : S.card ≤ N) (i) :
    g.P (push g F r S) i ≤ (1+toll B d r N (nV V))*r^(F S) := by
  let W := g.W B b x
  have wp := weights g f b x
  obtain ⟨T,h,e⟩ := test.inc S
  let v a := ∑ y ∈ T, W y a
  let charge (k : V) := g.echo W k + (g.draw k).E (fun j => v (g.u k j)+v (g.v k j))
  have nn (a) : 0 ≤ v a := sum_nonneg fun _ _ => wp.1.pos _ _
  have pn (k) : 0 ≤ charge k :=
    add_nonneg (g.graph_nn wp.1.pos _ _) (Law.pos _ fun _ => add_nonneg (nn _) (nn _))
  have mp := f.mp
  have bp := f.bp
  have dp := f.dp
  have total : ∑ k, charge k ≤ 4*B+((N:ℝ)+1)*(2*nV V*d) := by
    unfold charge
    rw [sum_add_distrib]
    apply add_le_add (echo_cap g f b x)
    simp_rw [g.marginal v]
    rw [sum_comm]
    have a (j) : ∑ k, g.degree true k j * v j ≤ B*v j := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (g.hit_total f.cols j) (nn _)
    refine (sum_le_sum (s:=univ) (fun j _ => a j)).trans ?_
    rw [← mul_sum]
    unfold v
    rw [sum_comm]
    have t := sum_le_card_nsmul T (fun y => ∑ j, W y j) _ (fun y _ => wp.2.1 y)
    rw [nsmul_eq_mul] at t
    refine (mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ B)).trans ?_
    rw [show B*(T.card*(2*nV V*d/B)) = T.card*(2*nV V*d) by field_simp]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : T.card ≤ N+1)) (by positivity)
  have point (k) : push g F r S k ≤ r^(F S)*(1+r^2*charge k) := by
    have l (j) : r^F (insert (g.u k j) (insert (g.v k j) S)) ≤
        r^(F S)*(1+r^2*(W (g.u k j) (g.v k j)+(v (g.u k j)+v (g.v k j)))) := by
      apply tilt rp (test.cap _ _ _)
      · rw [← add_assoc (W _ _)];exact e _ _
      exact add_nonneg (wp.1.pos _ _) (add_nonneg (nn _) (nn _))
    refine ((g.draw k).mono l).trans ?_
    rw [Law.scale,Law.add,Law.scale,Law.add]
    exact mul_le_mul_of_nonneg_left (add_le_add (g.draw k).one le_rfl) (by positivity)
  refine ((g.draw i).mono (fun j => point (g.y i j))).trans ?_
  rw [Law.scale,Law.add,Law.scale,mul_comm _ (r^(F S))]
  have u := (P_cap g f pn i).trans (mul_le_mul_of_nonneg_left total (by positivity : 0 ≤ B/nV V))
  exact mul_le_mul_of_nonneg_left (add_le_add (g.draw i).one
    (mul_le_mul_of_nonneg_left u (sq_nonneg _))) (by positivity)

theorem muted {c : V → Bool} (paint : Painted g c) (test : Test (g.W B b x) F)
    {i : V} (n : c i ≠ shade c b x) (j) (S : Finset V) :
    F (insert (g.u i j) (insert (g.v i j) S)) ≤ F S := by
  obtain ⟨T,_,h⟩ := test.inc S
  have l := silent g (B:=B) paint b x (i:=g.u i j) (by rwa [paint.fst])
  have u := silent g (B:=B) paint b x (i:=g.v i j) (by rwa [paint.snd])
  have e (y) : g.W B b x y (g.u i j) = 0 := (g.W_sym _ _ _ _ _).trans (l _)
  have a (y) : g.W B b x y (g.v i j) = 0 := (g.W_sym _ _ _ _ _).trans (u _)
  simpa only [l,e,a,sum_const_zero,add_zero] using h (g.u i j) (g.v i j)
end Critical
end
end Green27.Repair
#print axioms Green27.Repair.Critical.drift
#print axioms Green27.Repair.Critical.muted

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab Geometry
open scoped Classical ComplexConjugate
noncomputable section
namespace Critical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable (g : System V E)
variable {B d : ℝ}
def expTest (F : Finset V → ℝ) (r : ℝ) (S : Finset V) (k : ℕ) (i : V) :=
  (g.sample (Shape.tail k) i).E (fun t => r^F (t.sup ∪ S))
theorem exp_step (F : Finset V → ℝ) (r : ℝ) (S : Finset V) (k : ℕ) (i : V) :
    expTest g F r S (k+1) i = (g.draw i).E (fun j =>
      expTest g F r (insert (g.u i j) (insert (g.v i j) S)) k (g.y i j)) := by
  unfold expTest;rw [g.tail_mean]
  simp only [Tree.sup,union_assoc,singleton_union,insert_union]

theorem exponential {c : V → Bool} (paint : Painted g c) (f : Flat g B d)
    {b x F} (test : Test (g.W B b x) F)
    {r : ℝ} (rp : 1 ≤ r) (N k : ℕ) {S : Finset V} (sz : S.card+2*k ≤ N) (i) :
    expTest g F r S k i ≤ (1+toll B d r N (nV V))^k*r^2*r^(F S) := by
  let D := toll B d r N (nV V)
  have pp : 0 < r := by linarith
  have np : 0 ≤ D := by
    have := f.mp;have := f.bp;have := f.dp;unfold D toll;positivity
  have z (S : Finset V) (x : V) : expTest g F r S 0 x ≤ r*r^(F S) := by
    simp only [expTest,Shape.tail,sample,Law.single,Tree.sup,singleton_union]
    exact (Real.rpow_le_rpow_of_exponent_le rp (test.last S x)).trans
      (by rw [Real.rpow_add pp,Real.rpow_one,mul_comm])
  have guard (k : ℕ) (S : Finset V) (l : S.card+2*k ≤ N) (i : V)
      (h : c i ≠ shade c b x) :
      expTest g F r S k i ≤ (1+D)^k*r*r^(F S) := by
    induction k using Nat.strong_induction_on generalizing S i with
    | h k ih =>
      cases k with
      | zero => simpa using z S i
      | succ k =>
        rw [exp_step]
        cases k with
        | zero =>
          refine le_trans ?_ (const_le (g.draw i) (by positivity))
          apply Law.mono
          intro j
          refine (z _ _).trans ?_
          exact mul_le_mul (le_mul_of_one_le_left pp.le (one_le_pow₀ (by linarith)))
            (Real.rpow_le_rpow_of_exponent_le rp (muted g paint test h j S))
            (by positivity) (by positivity)
        | succ k =>
          have a := drift g f test rp (S:=S) (N:=N) (by omega) i
          let A := (1+D)^k*r
          have ap : 0 ≤ A := by unfold A;positivity
          have cmp : A*((1+D)*r^(F S)) ≤ (1+D)^(k+1+1)*r*r^(F S) := by
            rw [show A*((1+D)*r^(F S))=(1+D)^(k+1)*r*r^(F S) by unfold A; rw [pow_succ];ring]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by linarith) (Nat.le_succ _)) pp.le) (by positivity)
          refine le_trans ?_ ((mul_le_mul_of_nonneg_left a ap).trans cmp)
          rw [P,← Law.scale]
          apply Law.mono
          intro j
          rw [exp_step,push,← Law.scale]
          apply Law.mono
          intro e
          let U := insert (g.u (g.y i j) e) (insert (g.v (g.y i j) e) S)
          let T := insert (g.u i j) (insert (g.v i j) S)
          have sl : T.card ≤ S.card+2 := by
            have := card_insert_le (g.u i j) (insert (g.v i j) S)
            have := card_insert_le (g.v i j) S
            unfold T;omega
          refine (ih k (by omega) _ (by
            have := card_insert_le (g.u (g.y i j) e) (insert (g.v (g.y i j) e) T)
            have := card_insert_le (g.v (g.y i j) e) T
            change (insert _ (insert _ T)).card+2*k ≤ N;omega)
            _ (by simpa only [paint.next,Bool.not_not] using h)).trans ?_
          apply mul_le_mul_of_nonneg_left _ ap
          apply Real.rpow_le_rpow_of_exponent_le rp
          rw [show insert (g.u (g.y i j) e) (insert (g.v (g.y i j) e) (insert (g.u i j) (insert (g.v i j) S))) =
            insert (g.u i j) (insert (g.v i j) U) by unfold U;ext;simp;tauto]
          exact muted g paint test h j U
  cases k with
  | zero =>
    rw [pow_zero,one_mul]
    exact (z _ _).trans (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
  | succ k =>
    by_cases a : c i ≠ shade c b x
    · exact (guard _ _ sz _ a).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by nlinarith) (show 0 ≤ (1+D)^(k+1) by positivity)) (by positivity))
    rw [exp_step]
    refine le_trans ?_ (const_le (g.draw i) (show 0 ≤ (1+D)^(k+1)*r^2*r^(F S) by positivity))
    apply Law.mono
    intro j
    refine (guard k _ (by
      have := card_insert_le (g.u i j) (insert (g.v i j) S)
      have := card_insert_le (g.v i j) S
      omega) _ (by rw [paint.next,not_not.mp a];simp)).trans ?_
    have t := Real.rpow_le_rpow_of_exponent_le rp (test.cap S (g.u i j) (g.v i j))
    rw [Real.rpow_add pp,Real.rpow_one] at t
    refine (mul_le_mul_of_nonneg_left t (show 0 ≤ (1+D)^k*r by positivity)).trans ?_
    rw [pow_succ]
    linarith only [show 0 ≤ (1+D)^k*D*r^2*r^(F S) by positivity]
end Critical
end
end Green27.Repair
#print axioms Green27.Repair.Critical.exponential
end

/- CritScale -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab Geometry
open scoped Classical ComplexConjugate
noncomputable section
namespace Critical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
def len (B m : ℝ) := ⌈Real.log m/(16*B)⌉₊
def N (B m : ℝ) := 2*len B m+1
def cutoff (B : ℝ) := B*(8*1024^2)
variable {m d B K ρ η : ℝ}
local notation "ε" => ((1:ℝ)/128)

structure Ready (m B K d : ℝ) : Prop where
  big : Big m ε
  bp : 3 ≤ B
  kp : 1 ≤ K
  bk : B+K+1 ≤ m^ε
  dp : 0 ≤ d
  crit : d*(Real.sqrt m*Real.log m) ≤ K

theorem log_one (s : Big m ε) : 1 ≤ Real.log m := by
  have a := s.inv
  have b := Real.rpow_le_rpow_of_exponent_le s.one (by norm_num : ε ≤ 1)
  rw [Real.rpow_one] at b
  have l := Real.log_le_log (by norm_num : (0:ℝ)<2*2) (show 2*2 ≤ m by linarith)
  rw [Real.log_mul (by norm_num) (by norm_num)] at l
  linarith [Green27.Repair.Critical.half_log]

namespace Ready
variable (r : Ready m B K d)
include r
theorem ma : At m m 1 := ⟨r.big.pos.le,by rw [Real.rpow_one]⟩
theorem ba : At m B ε := ⟨by linarith [r.bp],by linarith [r.kp,r.bk]⟩
theorem ratio : At m (B/m) (ε-1) := by
  have p := r.big.pos
  have b := r.ba
  rw [div_eq_mul_inv]
  exact b.mul ⟨by positivity,by rw [Real.rpow_neg p.le,Real.rpow_one]⟩ r.big
theorem log : 1 ≤ Real.log m := log_one r.big
theorem length : 1 ≤ len B m ∧ (N B m:ℝ)+1 ≤ 6*Real.log m := by
  have p := r.bp
  have t := r.log
  have a : 0 < Real.log m/(16*B) := by positivity
  refine ⟨Nat.ceil_pos.mpr a,?_⟩
  unfold N len;push_cast
  linarith [Nat.ceil_lt_add_one a.le,div_le_self (by linarith : 0 ≤ Real.log m)
    (by linarith : (1:ℝ) ≤ 16*B)]

theorem cnt : At m ((N B m:ℝ)+1) (3*ε) := by
  have s := r.big
  have c : At m 6 ε := ⟨by norm_num,by linarith [s.inv]⟩
  exact ((c.mul s.log_size s).up s (by norm_num : ε+2*ε ≤ 3*ε)).sub (by positivity) r.length.2

theorem leN : (len B m:ℝ) ≤ N B m := by unfold N;push_cast;linarith [Nat.cast_nonneg (len B m) (α:=ℝ)]
theorem da : At m d (ε-1/2) := by
  have p := r.big.pos
  have l := r.log
  refine ⟨r.dp,?_⟩
  rw [Real.rpow_sub p,← Real.sqrt_eq_rpow,le_div_iff₀ (by positivity)]
  have t := mul_le_mul_of_nonneg_left l (mul_nonneg r.dp (Real.sqrt_nonneg m))
  linarith only [t,r.crit,r.kp,r.bk,r.bp]

theorem collide :
    (len B m:ℝ)*((N B m:ℝ)*d) ≤ 1/8 := by
  have s := r.big
  have a := r.cnt.sub (Nat.cast_nonneg (N B m) (α:=ℝ)) (by linarith)
  have l := a.sub (Nat.cast_nonneg _) r.leN
  have k := l.mul (a.mul r.da s) s
  have u : At m 8 ε := ⟨by norm_num,by linarith [s.inv]⟩
  have t := ((k.mul u s).up s (b:=0) (by norm_num)).2
  rw [Real.rpow_zero] at t;linarith only [t]

theorem toll_bound : (1+toll B d (m^ε) (N B m) m)^len B m ≤ 2 := by
  have s := r.big
  have p := s.pos
  have two := s.const (x:=2) (by norm_num) le_rfl
  have four : At m 4 ε := ⟨by norm_num,by linarith [s.inv]⟩
  have a := four.mul r.ba s
  have b := r.cnt.mul ((two.mul r.ma s).mul r.da s) s
  have c := a.add b s (c:=3/5) (by norm_num) (by norm_num)
  have f := s.power ε
  have u : At m (toll B d (m^ε) (N B m) m) (-1/4) := by
    unfold toll;rw [pow_two]
    exact ((f.mul f s).mul (r.ratio.mul c s) s).up s (by norm_num)
  have l := r.cnt.sub (Nat.cast_nonneg _) (r.leN.trans (le_add_of_nonneg_right zero_le_one))
  have t := (((l.mul u s).mul two s).up s (b:=0) (by norm_num)).2
  rw [Real.rpow_zero] at t
  have y := u.1
  apply (Real.log_le_log_iff (by positivity) (by norm_num)).mp
  rw [Real.log_pow]
  have e := Real.log_le_sub_one_of_pos (show 0 < 1+toll B d (m^ε) (N B m) m by linarith)
  linarith only [Green27.Repair.Critical.half_log,t,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (len B m) (α:=ℝ))]
end Ready
end Critical
end
end Green27.Repair
#print axioms Green27.Repair.Critical.Ready.collide
#print axioms Green27.Repair.Critical.Ready.toll_bound
end

/- CritSurvive -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab Geometry
open scoped Classical ComplexConjugate
noncomputable section
namespace Critical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable (g : System V E)
variable {B d : ℝ}
variable {K : ℝ} {color : V → Bool}

def testAt (B : ℝ) (j : Bool × V × Option V) : Finset V → ℝ :=
  match j.2.2 with
  | none => wall (g.W B j.1 j.2.1) (2*(1024:ℝ))
  | some y => fun S => loadAt (g.W B j.1 j.2.1) S y/2

theorem sufficient (B : ℝ) (sp : Flat g B d)
    (p : 0 < nV V) {S : Finset V} (h : ∀ j, testAt g B j S ≤ (1024:ℝ)) :
    g.SparseLeaves (cutoff B) S := by
  intro b x
  have e (y : V) : loadAt (g.W B b x) S y ≤ 2*(1024:ℝ) := by
    have t : loadAt (g.W B b x) S y/2 ≤ (1024:ℝ) := h (b,x,some y)
    linarith
  have f : wall (g.W B b x) (2*(1024:ℝ)) S ≤ (1024:ℝ) := h (b,x,none)
  rw [wall,if_pos e,div_le_iff₀ (by norm_num)] at f
  exact (span_cap g sp b x S).trans (mul_le_mul_of_nonneg_left
    (by linarith only [f] : area (g.W B b x) S ≤ 8*(1024:ℝ)^2) (by linarith [sp.bp]))


def highTest (F : Finset V → ℝ) (t : Tree V E) : ℝ := if 1024 < F t.sup then 1 else 0

theorem high (sp : Flat g B d) (paint : Painted g color) (r : Ready (nV V) B K d)
    (b x) {F} (test : Test (g.W B b x) F) (i) :
    (g.policy 0 (len B (nV V)) i).E (highTest F) ≤ 1/(nV V)^6 := by
  let m := nV V
  let y := m^((1:ℝ)/128)
  have yp : 2 ≤ y := r.big.step
  have mp : 0 < m := sp.mp
  have q : 1 ≤ y := by linarith
  have u : y^(1024:ℝ) = m^8 := by
    unfold y
    rw [← Real.rpow_mul mp.le]
    norm_num
  have a := exponential g paint sp test q (N B m) (len B m) (S:=∅)
    (by simp [N]) i
  simp only [expTest,union_empty,test.init,Real.rpow_zero,mul_one] at a
  apply le_of_mul_le_mul_left _ (show 0 < m^8 by positivity)
  rw [← Law.scale]
  have est := a.trans (mul_le_mul_of_nonneg_right r.toll_bound (sq_nonneg y))
  refine le_trans ?_ (est.trans ?_)
  · apply Law.mono
    intro t
    unfold highTest
    split
    · rw [mul_one,← u]
      exact Real.rpow_le_rpow_of_exponent_le q (by linarith)
    rw [mul_zero];positivity
  change 2*y^2 ≤ m^8*(1/m^6)
  have y1 : y^3 ≤ m := by
    unfold y
    rw [← Real.rpow_mul_natCast mp.le]
    exact (Real.rpow_le_rpow_of_exponent_le r.big.one
      (show ((1:ℝ)/128)*↑(3:ℕ) ≤ 1 by norm_num)).trans (by rw [Real.rpow_one])
  rw [show m^8*(1/m^6)=m^2 by field_simp]
  have h : 1 ≤ m := r.big.one
  linarith [mul_le_mul_of_nonneg_right yp (sq_nonneg y),mul_le_mul_of_nonneg_left h mp.le]

theorem sparse (sp : Flat g B d) (paint : Painted g color) (r : Ready (nV V) B K d)
    (i : V) :
    massOf (g.policy 0 (len B (nV V)) i) (fun t => ¬g.SparseLeaves (cutoff B) t.sup) ≤ 1/8 := by
  let p := g.policy 0 (len B (nV V)) i
  let f := fun j => highTest (E:=E) (testAt g B j)
  have u (j) : p.E (f j) ≤ 1/(nV V)^6 := by
    obtain ⟨b,x,y⟩ := j
    have w := (weights g sp b x).1
    apply high g sp paint r b x
    cases y with
    | none => exact w.area_test (K:=2*1024) (by norm_num)
    | some y => exact w.degree_test y
  unfold massOf
  refine le_trans (p.mono (g:=fun t => ∑ j, f j t) ?_) ?_
  · intro t
    have nn (j) (_ : j ∈ univ) : 0 ≤ f j t := by unfold f highTest;split <;> norm_num
    unfold keep
    split
    · rename_i bad
      obtain ⟨j,hj⟩ := not_forall.mp (mt (sufficient g B sp sp.mp) bad)
      refine le_trans ?_ (single_le_sum nn (mem_univ j))
      exact le_of_eq (if_pos (lt_of_not_ge hj)).symm
    exact sum_nonneg nn
  rw [p.sum univ f]
  refine (sum_le_sum (s:=univ) (fun j _ => u j)).trans ?_
  have t : 4 ≤ nV V := by
    have e := Real.rpow_le_rpow_of_exponent_le r.big.one (by norm_num : (1:ℝ)/128 ≤ 1)
    rw [Real.rpow_one] at e
    have a := r.big.inv
    norm_num at a
    exact le_trans (by norm_num) (a.trans e)
  simpa only [sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_option,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,nV] using union_small t

theorem alive (sp : Flat g B d) (l i) : (g.policy 0 l i).mass = 1 := by
  change (g.sample (Shape.tail l) i).mass = 1
  induction l generalizing i with
  | zero => simp [Shape.tail,sample,Law.mass,Law.single]
  | succ k ih =>
    rw [Shape.tail,node_mass]
    have t (i) : (g.sample Shape.tip i).mass = 1 := by rw [sample];rfl
    simp only [t,ih,one_mul]
    exact sp.full _

theorem enough (sp : Flat g B d) (paint : Painted g color) (r : Ready (nV V) B K d) :
    g.Enough 0 (len B (nV V)) (cutoff B) := by
  intro i _
  let l := len B (nV V)
  let p := g.policy 0 l i
  have coll : p.E (bad ∅) ≤ 1/8 := by
    refine le_trans ?_ r.collide
    have pos : 1 ≤ l := r.length.1
    change (g.sample (Shape.tail l) i).E (bad ∅) ≤ (l:ℝ)*((↑(2*l+1:ℕ):ℝ)*d)
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show l≠0 by omega)
    rw [hj,Nat.cast_succ]
    exact g.collide_tail sp.dp sp.entry _ j i (by simp)
  have a := sparse g sp paint r i
  have e : p.mass ≤ massOf p (g.good (cutoff B)) + p.E (bad ∅) +
      massOf p (fun t => ¬g.SparseLeaves (cutoff B) t.sup) := by
    unfold massOf Law.mass
    rw [← Law.add,← Law.add]
    apply Law.mono
    intro t
    by_cases r : t.clean <;> by_cases s : g.SparseLeaves (cutoff B) t.sup <;>
      norm_num [good,keep,bad,r,s]
  have raw : p.mass=1 := alive g sp _ _
  change massOf p _ ≤ _ at a
  change 1/2 ≤ massOf p _
  linarith only [raw,coll,a,e]
end Critical
end
end Green27.Repair
#print axioms Green27.Repair.Critical.sparse
#print axioms Green27.Repair.Critical.enough
end

/- CritMoment -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab Geometry
open scoped Classical ComplexConjugate
noncomputable section
namespace Critical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable {m d B K ρ η : ℝ}
local notation "ε" => ((1:ℝ)/128)
structure Room (m B K d ρ η : ℝ) : Prop extends Ready m B K d where
  rp : 0 < ρ
  small : ρ ≤ 1/4
  decay : ρ ≤ Real.exp (-(16*B))
  tiny : m^(-ε) ≤ ρ
  ep : 0 < η
  eu : η ≤ 1
  leak : η*(12*K+cutoff B) ≤ ρ
  large : 8 ≤ η*Real.sqrt m

namespace Room
variable (r : Room m B K d ρ η)
include r
theorem local_cap {a : ℝ} (l : a ≤ N B m) :
    2*(η*Real.sqrt m)*(a*d)+(η*Real.sqrt m)^2*(cutoff B/m) ≤ ρ := by
  have z : a ≤ 6*Real.log m := by linarith [r.length.2]
  have mp := r.big.pos
  have ep := r.ep
  have bp := r.bp
  have v : 2*(η*Real.sqrt m)*(a*d) ≤ η*(12*K) := by
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right z r.dp)
      (by positivity : 0 ≤ 2*(η*Real.sqrt m)))
    linarith only [mul_le_mul_of_nonneg_left r.crit ep.le]
  have y : (η*Real.sqrt m)^2*(cutoff B/m)=η^2*cutoff B := by
    rw [mul_pow,Real.sq_sqrt mp.le];field_simp
  rw [y]
  linarith only [v,r.leak,mul_le_mul_of_nonneg_right
    (show η^2 ≤ η by nlinarith [r.eu]) (show 0 ≤ cutoff B by unfold cutoff;positivity)]

theorem leak_cap {a : ℝ} (p : 0 ≤ a) (l : a ≤ N B m) :
    2*(η*Real.sqrt m)*(a*B)+(η*Real.sqrt m)^2*(a*(a*(B/m))) ≤ m^(3/5:ℝ) ∧
      a*(η*Real.sqrt m) ≤ m^(3/5:ℝ) := by
  have s := r.big
  have b := r.cnt.sub p (l.trans (le_add_of_nonneg_right zero_le_one))
  have g : At m (η*Real.sqrt m) (1/2) := by
    have := r.ep;have := s.pos
    rw [Real.sqrt_eq_rpow]
    exact (s.power _).sub (by positivity) (mul_le_of_le_one_left (Real.rpow_nonneg s.pos.le _) r.eu)
  have x := ((s.const (x:=2) (by norm_num) le_rfl).mul g s).mul (b.mul r.ba s) s
  have y := (g.mul g s).mul (b.mul (b.mul r.ratio s) s) s
  rw [pow_two]
  exact ⟨(x.add y s (by norm_num) (by norm_num)).2,((b.mul g s).up s (by norm_num)).2⟩

theorem smoothing {k : ℕ} (l : k ≤ len B m) :
    B/m*((k+1:ℝ)*(B+ρ)^k*m^(3/5:ℝ)) ≤ ρ := by
  have s := r.big
  have p := s.pos
  have bp := r.bp
  have rp := r.rp
  have a : At m ((k:ℝ)+1) (3*ε) :=
    r.cnt.sub (by positivity) (add_le_add (le_trans (Nat.cast_le.mpr l) r.leN) le_rfl)
  have b : At m ((B+ρ)^k) (1/8) := by
    refine ⟨by positivity,?_⟩
    have t : (k:ℝ) ≤ Real.log m/(16*B)+1 :=
      (Nat.cast_le.mpr l).trans (Nat.ceil_lt_add_one (div_nonneg s.log_size.1 (by positivity))).le
    have u : Real.log (B+ρ) ≤ B := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < B+ρ by positivity),r.small]
    have v : Real.log (B+ρ) ≤ ε*Real.log m := by
      have e := Real.log_le_log (show 0 < B+ρ by positivity)
        (show B+ρ ≤ m^ε by linarith [r.bk,r.kp,r.small])
      rwa [Real.log_rpow p] at e
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_rpow p]
    have z := mul_le_mul_of_nonneg_right t (Real.log_nonneg (show 1 ≤ B+ρ by linarith))
    have y := mul_le_mul_of_nonneg_left u (show 0 ≤ Real.log m/(16*B) from
      div_nonneg s.log_size.1 (by positivity))
    rw [show Real.log m/(16*B)*B=Real.log m/16 by field_simp] at y
    linarith only [s.log_size.1,z,y,v]
  exact ((r.ratio.mul ((a.mul b s).mul (s.power (3/5)) s) s).up s
    (b:=-ε) (by norm_num)).2.trans r.tiny

theorem end_cap : ρ^len B m*(η*Real.sqrt m) ≤ ρ := by
  have mp := r.big.pos
  have bp := r.bp
  have q : ρ^len B m ≤ m^(-1:ℝ) := by
    have h : Real.log m/(16*B) ≤ (len B m:ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ (by positivity)] at h
    refine (pow_le_pow_left₀ r.rp.le r.decay _).trans ?_
    rw [← Real.exp_nat_mul,Real.rpow_def_of_pos mp,Real.exp_le_exp]
    linarith
  refine (mul_le_mul q (mul_le_of_le_one_left (Real.sqrt_nonneg _) r.eu)
    (mul_nonneg r.ep.le (Real.sqrt_nonneg _)) (by positivity)).trans ?_
  rw [Real.sqrt_eq_rpow,← Real.rpow_add mp]
  exact (Real.rpow_le_rpow_of_exponent_le r.big.one (by norm_num : (-1:ℝ)+1/2 ≤ -ε)).trans r.tiny
end Room
end Critical
end
end Green27.Repair
#print axioms Green27.Repair.Critical.Room.local_cap
#print axioms Green27.Repair.Critical.Room.leak_cap
#print axioms Green27.Repair.Critical.Room.smoothing
#print axioms Green27.Repair.Critical.Room.end_cap

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab Geometry
open scoped Classical ComplexConjugate
noncomputable section
namespace Critical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable (g : System V E)
variable {B d : ℝ}
variable {K ρ η : ℝ}
theorem path_cap (f : Flat g B d) (r : Room (nV V) B K d ρ η)
    (T : Finset V) (ht : T.card ≤ N B (nV V)) (ok : g.SparseLeaves (cutoff B) T) (x) :
    g.path (factors T (η*Real.sqrt (nV V))) (len B (nV V)) x ≤ 5*ρ := by
  let γ := η*Real.sqrt (nV V)
  let F := factors T γ
  have gp : 0 ≤ γ := mul_nonneg r.ep.le (Real.sqrt_nonneg _)
  have fc := factor_ge T gp
  have l : (T.card:ℝ) ≤ N B (nV V) := Nat.cast_le.mpr ht
  have rc (b i) : g.graph b i (extra F) ≤ ρ := by
    refine (g.edge_bound T gp b i).trans (le_trans ?_ (r.local_cap l))
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [nsmul_eq_mul] using sum_le_card_nsmul T (g.degree b i) d (fun j _ => f.degree b i j)
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [le_div_iff₀ f.mp,mul_comm]
    exact ok b i
  have leak (i) : g.leak F i ≤ ρ := rc true i
  obtain ⟨b,a⟩ := r.leak_cap (Nat.cast_nonneg _) l
  have v : ∑ i, g.leak F i ≤ (nV V)^(3/5:ℝ) := by
    refine (sum_le_sum (s:=univ) (fun i _ => g.edge_bound T gp true i)).trans ?_
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    refine le_trans ?_ b
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [sum_comm]
      simpa only [nsmul_eq_mul] using sum_le_card_nsmul T
        (fun j => ∑ i, g.degree true i j) B (fun j _ => g.hit_total f.cols j)
    exact mul_le_mul_of_nonneg_left (g.span_total T f.pair) (sq_nonneg _)
  have start : ∑ i, (F i-1) ≤ (nV V)^(3/5:ℝ) := by
    have e (i) : F i-1 = if i ∈ T then γ else 0 := by unfold F factors;split <;> ring
    simp only [e,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
    exact a
  have rp := r.rp
  have bp := f.bp
  have mp := f.mp
  have pm (k) (h : k ≤ len B (nV V)) (i) : g.P (g.path F k) i ≤ ρ :=
    (P_cap g f (g.path_pos fc k) i).trans ((mul_le_mul_of_nonneg_left
      (g.path_total fc (by linarith : 1 ≤ B) rp.le (by positivity)
        (g.by_columns f.cols) (rc false) v start k) (by positivity)).trans (r.smoothing h))
  have ind (k) (h : k ≤ len B (nV V)) (i) :
      g.path F k i ≤ 4*ρ+ρ^k*γ := by
    induction k generalizing i with
    | zero =>
      simp only [path,Shape.tail,weighted,excess,sample,Law.mass,Law.single,Tree.wt,pow_zero,one_mul]
      unfold F factors;split <;> linarith
    | succ k ih =>
      have step := g.path_next fc k i
      have m : g.bump F (g.path F k) i ≤ ρ*(4*ρ+ρ^k*γ) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (leak i) (by positivity))
        unfold System.leak
        rw [← right_scale]
        exact Law.mono _ (fun j => mul_le_mul_of_nonneg_left (ih (by omega) _) (extra_nn fc _ _))
      rw [pow_succ']
      linarith only [step,m,pm k (by omega) i,leak i,
        mul_le_mul_of_nonneg_left r.small rp.le,rp]
  exact (ind _ le_rfl x).trans (by linarith only [show ρ^len B (nV V)*γ ≤ ρ from r.end_cap])

theorem overlap {color : V → Bool} (paint : Painted g color)
    (f : Flat g B d) (r : Room (nV V) B K d ρ η) :
    g.Overlaps 0 (len B (nV V)) (cutoff B) (η*Real.sqrt (nV V)) (10*ρ) := by
  intro x hx T ht ok
  rw [pow_zero,one_mul] at ht
  refine (g.pruning (mul_nonneg r.ep.le (Real.sqrt_nonneg _))
    (enough g f paint r.toReady) hx T).trans ?_
  change 2*g.path _ _ x ≤ _
  linarith only [path_cap g f r T ht ok x]
end Critical
end
end Green27.Repair
#print axioms Green27.Repair.Critical.path_cap
#print axioms Green27.Repair.Critical.overlap
end

/- CritObservation -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab Geometry
open scoped Classical ComplexConjugate
noncomputable section
namespace Critical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable (g : System V E)
variable {B d : ℝ}
variable {K ρ η : ℝ}
theorem exact_approx {z : V → ℂ} (h : Exact g z) {δ : ℝ} (p : 0 ≤ δ) :
    g.approximate (Selected.signs V E) (ones V E) z δ := by
  refine ⟨h.1,fun i => ?_⟩
  rw [draw_eq]
  refine le_trans (le_of_eq (sum_eq_zero ?_)) p
  intro e _
  by_cases t : g.p i e=0
  · simp [t]
  have k : z i=g.rhs (Selected.signs V E) (ones V E) z i e := by
    change z i=1*conj (z (g.y i e))*z (g.u i e)*z (g.v i e)
    rw [one_mul,mul_assoc,← h.2 i e t,← Complex.inv_eq_conj (h.1 _)]
    have q := nz (h.1 (g.y i e))
    field_simp
  rw [← k,sub_self,norm_zero,mul_zero]

theorem decode_mean {color : V → Bool} (f : Flat g B d) (a : Painted g color)
    (r : Room (nV V) B K d ρ η) :
    let γ := η*Real.sqrt (nV V)
    ∃ estimate : Obs V → V → ℂ, ∀ z, Exact g z → ∀ i,
      ∑ o, Observe.dist univ γ z o * ‖estimate o i-z i‖^2 ≤ 10*ρ := by
  intro γ
  let k := len B (nV V)
  have mass := enough g f a r.toReady
  have rt (i) : i ∈ g.roots 0 k := mem_filter.mpr ⟨mem_univ _,by rw [alive g f];norm_num⟩
  let s := Selected.signs V E
  let w := ones V E
  let data (i) := g.conditional (Shape.plan 0 k) i (g.good (cutoff B)) s w
    (lt_of_lt_of_le (by norm_num) (mass _ (rt i)))
  refine ⟨fun o i => (data i).evalAt (read γ o),?_⟩
  intro z h i
  have ev : (data i).evalAt z = z i := by
    by_contra ne
    have p := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
    have t : 0 < (Shape.plan 0 k).steps := by
      rw [Shape.plan,Shape.full,Shape.tail_steps];exact r.length.1
    have l := g.conditional_bias (Shape.plan 0 k) i (g.good (cutoff B)) s w
      (mass i (rt i)) (fun _ a => a.1) p t (exact_approx g h (by positivity))
    change ‖(data i).evalAt z-z i‖ ≤ ‖(data i).evalAt z-z i‖/8 at l
    linarith
  have t := (data i).variance r.large (g.overlap_at s w mass (overlap g a f r) (rt i)) h.1
  rw [ev] at t
  exact t

theorem triangle (x y z : V → ℂ) :
    sq (x-y) ≤ 2*sq (z-x)+2*sq (z-y) := by
  unfold sq
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum;intro i _
  simp only [Pi.sub_apply]
  have a := norm_sub_le (z i-y i) (z i-x i)
  rw [sub_sub_sub_cancel_left] at a
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) a 2,
    sq_nonneg (‖z i-y i‖-‖z i-x i‖)]
end Critical
end
end Green27.Repair
#print axioms Green27.Repair.Critical.exact_approx
#print axioms Green27.Repair.Critical.decode_mean
#print axioms Green27.Repair.Critical.triangle

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab Geometry
open scoped Classical ComplexConjugate
noncomputable section
namespace Critical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable (g : System V E)
variable {B d : ℝ}
variable {K ρ η : ℝ}
theorem coarse_aux (f : Flat g B d) (r : Room (nV (V × Bool)) (4*B) K (2*d) ρ η)
    (T : Finset (V → ℂ)) (sat : ∀ z ∈ T, Exact g z)
    (sep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ sq (x-y) < 100*ρ*nV V) :
    (T.card:ℝ) ≤ Real.exp ((2+32/η)*Real.sqrt (nV V)) := by
  obtain ⟨a,h⟩ := decode_mean _ (flat_dup g f) (painted g) r
  let γ := η*Real.sqrt (nV (V × Bool))
  let R (o : Obs (V × Bool)) (i : V) := a o (i,false)
  let w (z : V → ℂ) := Observe.dist univ γ (twice z)
  let P (z : V → ℂ) (o : Obs (V × Bool)) := if z ∈ T then w z o else 0
  let hit (z : V → ℂ) (o : Obs (V × Bool)) := sq (R o-z) ≤ 20*ρ*nV V
  have rp := r.rp
  have mp := f.mp
  have wp (z) (hz : z ∈ T) (o) : 0 ≤ w z o ∧ w z o ≤ envelope univ γ o :=
    dist_le _ r.large (exact_twice g (sat _ hz)).1 o
  have top (o : Obs (V × Bool)) : 0 ≤ envelope univ γ o :=
    (dist_le univ r.large (Z:=fun _ => 1) (fun _ => norm_one) o).1.trans
      (dist_le univ r.large (Z:=fun _ => 1) (fun _ => norm_one) o).2
  have k : (T.card:ℝ) ≤ 2*∑ o : Obs (V × Bool), envelope univ γ o := by
    apply packing T P (envelope univ γ) hit
    · intro z hz
      have a1 : ∑ o, w z o*sq (R o-z) ≤ nV V*(10*ρ) := by
        unfold sq
        simp only [Pi.sub_apply,mul_sum]
        rw [sum_comm]
        have b := sum_le_sum (s:=univ) fun i (_ : i ∈ (univ : Finset V)) =>
          h (twice z) (exact_twice g (sat _ hz)) (i,false)
        rw [sum_const,nsmul_eq_mul,card_univ] at b
        exact b
      have b (o) : 20*ρ*nV V*w z o ≤ w z o*sq (R o-z) +
          20*ρ*nV V*(if hit z o then P z o else 0) := by
        simp only [P,if_pos hz]
        split
        · exact le_add_of_nonneg_left (mul_nonneg (wp z hz o).1
            (sum_nonneg fun _ _ => sq_nonneg _))
        rename_i n
        rw [mul_zero,add_zero,mul_comm]
        exact mul_le_mul_of_nonneg_left (le_of_not_ge n) (wp z hz o).1
      have u := sum_le_sum (s:=univ) fun o _ => b o
      have sum : ∑ o, w z o = 1 := dist_one _ _ _
      rw [← mul_sum,sum, sum_add_distrib,← mul_sum] at u
      apply le_of_mul_le_mul_left _ (show 0 < 20*ρ*nV V by positivity)
      linarith only [a1,u]
    · exact top
    · intro z o
      unfold P;split
      · exact (wp _ (by assumption) _).2
      exact top o
    intro z hz y hy ne o i j
    unfold hit at i j
    exact sep _ hz _ hy ne (by linarith only [i,j,triangle z y (R o),mul_pos rp mp])
  rw [env_total,card_univ] at k
  have u := envelope_bound r.ep r.big.two 1
  rw [pow_one,Nat.cast_one] at u
  refine k.trans (u.trans (Real.exp_le_exp.mpr ?_))
  have t : Real.sqrt (Fintype.card (V × Bool)) ≤ 2*Real.sqrt (nV V) := by
    change Real.sqrt (nV (V × Bool)) ≤ _
    rw [twice_size,Real.sqrt_le_iff,mul_pow,Real.sq_sqrt mp.le]
    exact ⟨by positivity,by linarith⟩
  have e := r.ep
  refine (mul_le_mul_of_nonneg_left t (by positivity)).trans ?_
  exact le_of_eq (by ring)

theorem rev (z x : V → ℂ) : sq (z-x)=sq (x-z) := by
  unfold sq;apply sum_congr rfl;intro i _
  rw [Pi.sub_apply,Pi.sub_apply,norm_sub_rev]

theorem net_coarse (f : Flat g B d) (r : Room (nV (V × Bool)) (4*B) K (2*d) ρ η)
    {S : Set (V → ℂ)} (sat : ∀ z ∈ S, Exact g z) :
    Cells S (Real.exp ((2+32/η)*Real.sqrt (nV V))) (near (Real.sqrt (400*ρ*nV V))) := by
  have p := f.mp
  have rp := r.rp
  apply net S (fun x y => sq (x-y) < 100*ρ*nV V)
    (fun x y => by rw [rev];exact id)
    (fun x => by simp [sq];positivity)
  · intro T ht sep
    exact coarse_aux g f r T (fun i h => sat i (ht h)) sep
  intro x y z a b
  unfold near
  rw [Real.sq_sqrt (by positivity)]
  rw [rev x] at a
  rw [rev y] at b
  linarith only [triangle x y z,a,b]
end Critical
end
end Green27.Repair
#print axioms Green27.Repair.Critical.coarse_aux
#print axioms Green27.Repair.Critical.net_coarse
end

/- CritRefine -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab Geometry
open scoped Classical ComplexConjugate
noncomputable section
namespace Critical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable {m B d K ρ η : ℝ}

theorem room_for (bp : 3 ≤ B) (kp : 1 ≤ K) :
    ∃ (n : ℕ) (ρ η : ℝ), 0 < η ∧ 0 < ρ ∧ 4096*B*(400*ρ) ≤ 1 ∧
    ∀ (m : ℕ) (d : ℝ), n ≤ m → 0 ≤ d → d*(Real.sqrt m*Real.log m) ≤ K →
      Room m B K d ρ η := by
  let ρ := min (Real.exp (-(16*B))) (1/(4096*B*400))
  have p : 0 < ρ := by unfold ρ;positivity
  have le : 4096*B*(400*ρ) ≤ 1 := by
    have a : ρ ≤ 1/(4096*B*400) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at a;linarith
  have q : ρ ≤ 1/4 := by nlinarith
  let η := min 1 (ρ/(12*K+cutoff B))
  have c : 0 < cutoff B := by unfold cutoff;positivity
  have e : 0 < η := by unfold η;positivity
  obtain ⟨n,h⟩ := large_for (by norm_num : (0:ℝ)<1/128) (max (B+K+1) (max ρ⁻¹ (8/η)))
  refine ⟨n,ρ,η,e,p,le,?_⟩
  intro m d l dp r
  obtain ⟨s,b⟩ := h m l
  obtain ⟨b₁,t⟩ := max_le_iff.mp b
  obtain ⟨b₂,b₃⟩ := max_le_iff.mp t
  refine ⟨⟨s,bp,kp,b₁,dp,r⟩,p,q,min_le_left _ _,?_,e,min_le_left _ _,?_,?_⟩
  · rw [Real.rpow_neg s.pos.le,← one_div]
    simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (by positivity) b₂
  · exact (le_div_iff₀ (by positivity : 0 < 12*K+cutoff B)).mp (min_le_right _ _)
  rw [mul_comm,← div_le_iff₀ e,Real.sqrt_eq_rpow]
  exact b₃.trans (Real.rpow_le_rpow_of_exponent_le s.one (by norm_num))

theorem double_crit (p : 4 ≤ m) (dp : 0 ≤ d) (h : d*(Real.sqrt m*Real.log m) ≤ K) :
    2*d*(Real.sqrt (2*m)*Real.log (2*m)) ≤ 8*K := by
  have l := Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : 2 ≤ m)
  have b : Real.sqrt (2*m) ≤ 2*Real.sqrt m := by
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by linarith)]
    exact ⟨by positivity,by linarith⟩
  have g : Real.log (2*m) ≤ 2*Real.log m := by
    rw [Real.log_mul (by norm_num) (by positivity)];linarith
  have t := mul_le_mul b g (Real.log_nonneg (by linarith)) (by positivity)
  linarith only [h,mul_le_mul_of_nonneg_left t dp]

def rounds (m : ℝ) := ⌈8*Real.log m⌉₊
theorem steps (p : 4 ≤ m) :
    (rounds m:ℝ) ≤ 10*Real.log m ∧ 8*Real.sqrt m ≤ 2^rounds m := by
  have b : 1 ≤ Real.log m := by
    have t := Real.log_le_log (by norm_num : (0:ℝ)<2*2) (by linarith : 2*2 ≤ m)
    rw [Real.log_mul (by norm_num) (by norm_num)] at t;linarith [Green27.Repair.Critical.half_log]
  have e : 8*Real.log m ≤ (rounds m:ℝ) := Nat.le_ceil _
  refine ⟨by unfold rounds;linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 8*Real.log m)],?_⟩
  have q : Real.sqrt m ≤ m := by rw [Real.sqrt_le_iff];constructor <;> nlinarith
  refine le_trans (b:=m^4) ?_ ?_
  · nlinarith only [q,show 8*m ≤ m^4 by
      have t := pow_le_pow_left₀ (by norm_num) p 3
      nlinarith [mul_le_mul_of_nonneg_right t (by linarith : 0 ≤ m)]]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_pow]
  norm_num
  nlinarith [Green27.Repair.Critical.half_log]
end Critical
end
end Green27.Repair
#print axioms Green27.Repair.Critical.room_for
#print axioms Green27.Repair.Critical.double_crit
#print axioms Green27.Repair.Critical.steps

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab Geometry
open scoped Classical ComplexConjugate
noncomputable section
namespace Critical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable (g : System V E)
variable {B d : ℝ}
variable {m K ρ η : ℝ}
theorem refine_net (f : Flat g B d) {S : Set (V → ℂ)} (sat : ∀ z ∈ S, Exact g z)
    {t A : ℝ} (tp : 0 < t) (sm : 4096*B*t^2 ≤ nV V)
    (initial : Cells S (Real.exp A) (near t)) (k : ℕ) :
    Cells S (Real.exp (A+k*(200000*nV V*d))) (near (t/2^k)) := by
  induction k with
  | zero => simpa using initial
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,Real.exp_add _ (200000*nV V*d),
      pow_succ,← div_div]
    apply ih.refine (Real.exp_pos _).le
    intro U u ne h
    have b := f.bp
    have e := div_le_self tp.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=k))
    exact halve g f (fun _ l => sat _ (u l)) (by positivity)
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e 2) (by positivity)).trans sm) ne h

theorem cover (f : Flat g B d) (r : Room (nV (V × Bool)) (4*B) (8*K) (2*d) ρ η)
    (small : 4096*(4*B)*(400*ρ) ≤ 1) (m : 4 ≤ nV V)
    (up : d*(Real.sqrt (nV V)*Real.log (nV V)) ≤ K)
    {S : Set (V → ℂ)} (sat : ∀ z ∈ S, Exact g z) :
    Cells S (Real.exp ((2+32/η+2000000*K)*Real.sqrt (nV V))) (closeOn univ) := by
  have bp := f.bp
  have mp := f.mp
  have p := r.rp
  let t := Real.sqrt (400*ρ*nV V)
  have ts : t^2=400*ρ*nV V := Real.sq_sqrt (by positivity)
  have sm : 4096*B*t^2 ≤ nV V := by rw [ts];linarith only [mul_le_mul_of_nonneg_right small mp.le,mp]
  have a : t ≤ Real.sqrt (nV V) :=
    Real.sqrt_le_sqrt (mul_le_of_le_one_left mp.le (by nlinarith))
  obtain ⟨k1,k2⟩ := steps m
  have e := refine_net g f sat (by unfold t;positivity) sm (net_coarse g f r sat) (rounds (nV V))
  apply e.mono
  · apply Real.exp_le_exp.mpr
    have d0 := f.dp
    have l := mul_le_mul_of_nonneg_right up (Real.sqrt_nonneg (nV V))
    rw [show d*(Real.sqrt (nV V)*Real.log (nV V))*Real.sqrt (nV V)=d*nV V*Real.log (nV V)
      by rw [show d*(Real.sqrt (nV V)*Real.log (nV V))*Real.sqrt (nV V) =
        d*(Real.sqrt (nV V))^2*Real.log (nV V) by ring,Real.sq_sqrt mp.le]] at l
    linarith only [l,mul_le_mul_of_nonneg_right k1 (show 0 ≤ nV V*d by positivity)]
  intro x y h i _
  have u : ‖x i-y i‖^2 ≤ sq (x-y) :=
    single_le_sum (s:=univ) (f:=fun j => ‖x j-y j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have q : t/2^rounds (nV V) ≤ 1/8 := by rw [div_le_iff₀ (by positivity)];linarith
  have tp : 0 < t := by unfold t;positivity
  have v := (u.trans h).trans (pow_le_pow_left₀ (by positivity) q 2)
  nlinarith
end Critical
end
end Green27.Repair
#print axioms Green27.Repair.Critical.refine_net
#print axioms Green27.Repair.Critical.cover
end

/- CritFrame -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab Geometry
open scoped Classical ComplexConjugate
noncomputable section
namespace Critical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
open Selected Additive Module Duality
variable {δ K n : ℝ} {R : ℕ}
def entry (δ n : ℝ) (R : ℕ) := (2+2*(R:ℝ))*(1/(δ*n/4))

theorem frame_flat [DecidableEq E] (f : Selected.Frame V E) (dp : 0 < δ) (du : δ < 1/2)
    (np : 0 < nV V) (mn : nV V ≤ n)
    (l : f.minimum (δ*n/4)) (t : f.bounded R) :
    Flat f.sys (32/δ) (entry δ n R) := by
  have m := np.trans_le mn
  have p : 0 < δ*n/4 := by positivity
  have z : 8*(1/(δ*n/4)) ≤ 32/δ/nV V := by
    rw [show 8*(1/(δ*n/4))=32/δ/n by field_simp;ring]
    exact div_le_div_of_nonneg_left (by positivity) np mn
  refine ⟨np,(le_div_iff₀ dp).mpr (by linarith),by unfold entry;positivity,
    ?_,?_,f.entry_cap p l t,?_,?_,fun i j => (f.pair_cap p l _ _).trans z⟩
  · intro i
    have e := f.no_loss p l i
    unfold System.loss at e;linarith
  · intro i j
    have a : ((f.star i).filter (fun e => f.y i e=j)).card ≤ 2 := f.twice i j
    refine (f.event p l i (fun e => f.y i e=j) _ (fun _ _ => le_rfl)).trans (le_trans ?_ z)
    exact mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr a).trans (by norm_num)) (by positivity)
  · intro b x j
    exact (f.local_cap p l t b x j).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  intro j
  refine (f.columns p l j).trans ?_
  field_simp;linarith

theorem entry_crit {m : ℝ} (dp : 0 < δ) (p : 4 ≤ m) (l : m ≤ n) (r : 1 ≤ R)
    (cap : (R:ℝ) * Real.log n ≤ K*Real.sqrt n) :
    entry δ n R * (Real.sqrt m*Real.log m) ≤ 16*K/δ := by
  have mp : 0 < m := by linarith
  have np : 0 < n := by linarith
  have b : 1 ≤ (R:ℝ) := by exact_mod_cast r
  have z := mul_le_mul (Real.sqrt_le_sqrt l) (Real.log_le_log mp l)
    (Real.log_nonneg (by linarith)) (Real.sqrt_nonneg _)
  have a := Real.log_nonneg (show 1 ≤ n by linarith)
  refine (mul_le_mul_of_nonneg_left z (show 0 ≤ entry δ n R by unfold entry;positivity)).trans ?_
  have e := mul_le_mul_of_nonneg_left cap (Real.sqrt_nonneg n)
  rw [show Real.sqrt n*(K*Real.sqrt n)=K*n by
      rw [mul_left_comm,← pow_two,Real.sq_sqrt np.le]] at e
  unfold entry
  field_simp
  linarith only [e,mul_le_mul_of_nonneg_right b
    (mul_nonneg (Real.sqrt_nonneg n) a)]

theorem from_rows {g : System V E} {R : Set (V → ℤ)}
    (h : includes R g (signs V E)) {z} (hz : z ∈ solutions R) :
    Exact g z := by
  refine ⟨hz.1,?_⟩
  intro x e p
  have t := row_exact h hz x e p
  change z x=1*conj (z (g.y x e))*z (g.u x e)*z (g.v x e) at t
  rw [one_mul,← Complex.inv_eq_conj (hz.1 _)] at t
  have a := nz (hz.1 (g.y x e))
  rw [t]
  field_simp
end Critical
end
end Green27.Repair
#print axioms Green27.Repair.Critical.frame_flat
#print axioms Green27.Repair.Critical.entry_crit
#print axioms Green27.Repair.Critical.from_rows

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab Geometry
open scoped Classical ComplexConjugate
noncomputable section
namespace Critical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
open Selected Additive Module Duality
variable {δ K n : ℝ} {R : ℕ}
def Transfer (δ K : ℝ) (N : ℕ) (C : ℝ) :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A S : Finset G) (R : ℕ),
    N ≤ A.card → (R:ℝ)*Real.log A.card ≤ K*Real.sqrt A.card →
    S ⊆ A → δ*A.card/4 ≤ (S.card:ℝ) →
    ∀ (E : Type) [Fintype E] [DecidableEq E] (f : Selected.Frame S E),
      f.minimum (δ*A.card/4) → f.bounded R →
      (∀ x, ∀ e ∈ f.star x, x.val+(f.y x e).val=(f.u x e).val+(f.v x e).val) →
      growth A.card R C S

theorem transfer (dp : 0 < δ) (du : δ < 1/2) (kp : 1 ≤ K) :
    ∃ N C, 2 ≤ N ∧ 0 < C ∧ Transfer δ K N C := by
  let B := 32/δ
  let J := 16*K/δ
  have b : 3 ≤ B := (le_div_iff₀ dp).mpr (by linarith)
  have j : 1 ≤ J := (le_div_iff₀ dp).mpr (by linarith)
  obtain ⟨M,ρ,η,ep,rp,small,u⟩ := room_for (by linarith : 3 ≤ 4*B) (by linarith : 1 ≤ 8*J)
  let N := max 2 ⌈4*(M+4:ℝ)/δ⌉₊
  let c := 2+32/η+2000000*J
  have pc : 3 ≤ c := by unfold c; linarith [show 0 ≤ 32/η by positivity]
  refine ⟨N,bigC δ (c+3),le_max_left _ _,lt_of_lt_of_le (by linarith : 0<c+3)
    (le_max_left _ _),?_⟩
  intro G _ _ A S R n up sub sz E _ _ f l t eq
  have n2 := (max_le_iff.mp n).1
  have np : (0:ℝ) < A.card := by positivity
  have pp : 0 < δ*A.card/4 := by positivity
  have m1 : (M:ℝ)+4 ≤ (S.card:ℝ) := by
    have y := Nat.le_of_ceil_le (max_le_iff.mp n).2
    rw [div_le_iff₀ dp] at y
    linarith
  have m2 : M ≤ Fintype.card S := by rw [Fintype.card_coe];exact_mod_cast (by linarith : (M:ℝ) ≤ S.card)
  have sm : 4 ≤ nV S := by rw [nV,Fintype.card_coe];linarith [Nat.cast_nonneg M (α:=ℝ)]
  have mm : nV S ≤ (A.card:ℝ) := by rw [nV,Fintype.card_coe]; exact_mod_cast card_le_card sub
  have rs : 1 ≤ R := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by exact_mod_cast pp.trans_le sz)
    let y : S := ⟨x,hx⟩
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (f.star y).card by exact_mod_cast pp.trans_le (l y))
    have k := t y (f.u y j)
    have w := card_pos.mpr (show ((f.star y).filter
      (fun e => f.u y e=f.u y j ∨ f.v y e=f.u y j)).Nonempty from
      ⟨j,mem_filter.mpr ⟨hj,Or.inl rfl⟩⟩)
    omega

  let d := entry δ A.card R
  have sp : Flat f.sys B d := frame_flat f dp du (by linarith) mm l t
  have yd : d*(Real.sqrt (nV S)*Real.log (nV S)) ≤ J := entry_crit dp sm mm rs up
  have m3 : M ≤ Fintype.card (↥S × Bool) := by rw [Fintype.card_prod,Fintype.card_bool];omega
  have dbl := double_crit sm sp.dp yd
  rw [← twice_size] at dbl
  have r : Room (nV (↥S × Bool)) (4*B) (8*J) (2*d) ρ η :=
    u _ _ m3 (mul_nonneg (by norm_num) sp.dp) dbl
  have inc := exact_rows f eq
  have rank := f.rank dp (by linarith) mm l rs t _ (row_real inc)
  have a := cover f.sys sp r small sm yd (S:=solutions (relations S))
    (fun _ hz => from_rows inc hz)
  intro h hh Y
  have u := refine_lifts (fun _ z => z.1 : short (relations S)) a h hh
  have hp : (1:ℝ) ≤ h := by exact_mod_cast hh
  have q : Cells (solutions (relations S)) (cost c (nV S) 0 (finrank ℝ (space (relations S))) h)
      (fine (relations S) h) := by
    apply u.mono _ (fun _ _ => id)
    unfold cost
    rw [Nat.cast_zero,add_zero]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  have e := sumset_of_cover h hh q (a:=fun i : S => i.val) (fun _ b => b.2)
  simp only [univ_eq_attach S,attach_image_val] at e
  exact ⟨e.1,(log_bound pc (by linarith) hh (Nat.cast_nonneg _) e.2).trans
    (absorb (by linarith) dp mm hh rank)⟩
end Critical
end
end Green27.Repair
#print axioms Green27.Repair.Critical.transfer
end

/- CritEndpoint -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab Geometry
open scoped Classical ComplexConjugate
noncomputable section
namespace Critical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
open Selected Additive Selected.Table

/-- Uniform strengthening at the critical difference threshold. -/
def AllLengths : Prop :=
  ∀ δ K : ℝ, 0 < δ → δ < 1/2 → 1 ≤ K →
    ∃ (N : ℕ) (C : ℝ), 2 ≤ N ∧ 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G) (R : ℕ),
      let n := A.card
      N ≤ n → differences A R → (R:ℝ)*Real.log n ≤ K*Real.sqrt n →
      ((δ*(n:ℝ)^2 ≤ ((n.choose 2:ℕ):ℝ)-(restricted A).card →
        ∃ B ⊆ A, δ*n/4 ≤ (B.card:ℝ) ∧ growth n R C B) ∧
       ((∀ x ∈ A, δ*n ≤ ((A.filter (repeated A x)).card:ℝ)) → growth n R C A))

theorem all_lengths : AllLengths := by
  intro δ K dp du kp
  obtain ⟨N,C,n2,cp,h⟩ := transfer dp du kp
  refine ⟨N,C,n2,cp,?_⟩
  intro G _ _ A R n hn freq up
  obtain ⟨f,i,j⟩ := successors A
  have H : Links A f := ⟨i,j⟩
  have m : 2 ≤ A.card := n2.trans hn
  have ap := card_pos.mp (show 0 < A.card by omega)
  constructor
  · intro dense
    have e := dense_chosen dp dense
    obtain ⟨S,sub,sz,_,low⟩ := prune A (chosen A) (ends f) (inside H) (four H) (linear H)
      δ dp (by linarith) ap (by linarith [Nat.cast_nonneg (chosen A).card (α:=ℝ)])
    let T := retained (chosen A) (ends f) S
    have t : On A S f T := ⟨H,filter_subset _ _,fun _ ht => (mem_filter.mp ht).2⟩
    exact ⟨S,sub,sz,h G A S R hn up sub sz T t.frame (t.min_degree low)
      (t.bounded sub freq) t.additive⟩
  intro localDeg
  have t : On A A f (chosen A) := ⟨H,Subset.rfl,inside H⟩
  have low (x) (hx : x ∈ A) : δ*A.card/4 ≤ ((through (chosen A) (ends f) x).card:ℝ) := by
    have u : ((A.filter (repeated A x)).card:ℝ) ≤ (through (chosen A) (ends f) x).card :=
      Nat.cast_le.mpr (degree_full H x hx)
    have v : 0 ≤ δ*(A.card:ℝ) := by positivity
    have d : δ*A.card ≤ ((A.filter (repeated A x)).card:ℝ) := localDeg x hx
    linarith [localDeg x hx]
  have sz : δ*A.card/4 ≤ (A.card:ℝ) := by nlinarith [Nat.cast_nonneg A.card (α:=ℝ)]
  exact h G A A R hn up Subset.rfl sz (chosen A) t.frame (t.min_degree low)
    (t.bounded Subset.rfl freq) t.additive

def Target : Prop :=
  ∀ δ K : ℝ, 0 < δ → 0 < K →
    ∃ (N : ℕ) (C : ℝ), 2 ≤ N ∧ 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G),
      let n := A.card
      N ≤ n →
      δ*(n:ℝ)^2 ≤ ((n.choose 2:ℕ):ℝ)-(restricted A).card →
      (∀ v : G, v ≠ 0 →
        ((A.filter (fun x => x-v ∈ A)).card:ℝ) ≤ K*Real.sqrt n/Real.log n) →
      ∃ B ⊆ A, δ*n/4 ≤ (B.card:ℝ) ∧
        let Y : Set G := {x | Word B n x}
        Y.Finite ∧ Real.log (Y.ncard:ℝ) ≤ C*Real.sqrt n

theorem endpoint : Target := by
  intro δ K dp kp
  by_cases du : δ < 1/2
  case neg =>
    refine ⟨2,1,le_rfl,by norm_num,?_⟩
    intro G _ _ A n t den freq
    have nt : 0 < (n:ℝ) := by positivity
    have a : (↑(n.choose 2):ℝ)*2 ≤ (n:ℝ)*(n-1:ℝ) := by
      rw [Nat.choose_two_right,← Nat.cast_one (R:=ℝ),← Nat.cast_sub (show 1 ≤ n by omega)]
      exact_mod_cast Nat.div_mul_le_self (n*(n-1)) 2
    exfalso
    nlinarith [Nat.cast_nonneg (restricted A).card (α:=ℝ)]
  obtain ⟨N,C,n2,cp,H⟩ := all_lengths δ (max K 1) dp du (le_max_right _ _)
  refine ⟨N,C*(1+2*K),n2,by positivity,?_⟩
  intro G _ _ A n hn den freq
  have t := n2.trans hn
  have l : (2:ℝ) ≤ n := by exact_mod_cast t
  have logp := Real.log_pos (by linarith : 1 < (n:ℝ))
  have nt : 0 < (n:ℝ) := by linarith
  let R := ⌊K*Real.sqrt n/Real.log n⌋₊
  have diff : differences A R := fun v e => Nat.le_floor (freq v e)
  have up : (R:ℝ)*Real.log n ≤ K*Real.sqrt n :=
    (le_div_iff₀ logp).mp (Nat.floor_le (by positivity))
  obtain ⟨B,sub,size,g⟩ := (H G A R hn diff
    (up.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))).1 den
  obtain ⟨fin,cap⟩ := g n (by omega)
  refine ⟨B,sub,size,fin,cap.trans ?_⟩
  rw [Real.log_mul (by norm_num) nt.ne']
  have q := Real.log_le_log (by norm_num : (0:ℝ)<2) l
  linarith only [mul_le_mul_of_nonneg_left up cp.le,
    mul_le_mul_of_nonneg_left q (show 0 ≤ C*R by positivity)]
end Critical
end
end Green27.Repair
#print axioms Green27.Repair.Critical.all_lengths
#print axioms Green27.Repair.Critical.endpoint
end

/- CritDensity -/
section
namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab Geometry
open scoped Classical ComplexConjugate
noncomputable section
namespace Critical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
open Additive Selected
variable {G : Type} [AddCommGroup G] [DecidableEq G]
theorem diff_card (A : Finset G) (v : G) :
    (A.filter (fun x => x-v ∈ A)).card =
      ((A ×ˢ A).filter fun z => z.1-z.2=v).card := by
  apply card_bij (fun x _ => (x,x-v))
  · intro x h
    exact mem_filter.mpr ⟨mem_product.mpr (mem_filter.mp h),sub_sub_cancel x v⟩
  · exact fun _ _ _ _ e => congrArg Prod.fst e
  rintro ⟨x,y⟩ h
  obtain ⟨m,e⟩ := mem_filter.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp m
  change x-y=v at e
  subst v
  exact ⟨x,mem_filter.mpr ⟨hx,by rwa [sub_sub_cancel]⟩,by simp⟩

def duplicate (A : Finset G) := A.offDiag.filter fun p => repeated A p.1 p.2
theorem deficit (A : Finset G) :
    4*(restricted A).card+(duplicate A).card ≤ 4*A.card.choose 2 := by
  let rep (p : G × G) := if repeated A p.1 p.2 then 1 else (0:ℕ)
  have localSum (s) (hs : s ∈ restricted A) :
      4 + ∑ p ∈ fiber A s, rep p ≤ 2*(fiber A s).card := by
    obtain ⟨⟨x,y⟩,m,a⟩ := mem_image.mp hs
    have z := fiber_cases (show (x,y) ∈ fiber A s from mem_filter.mpr ⟨m,a⟩)
    by_cases k : (fiber A s).card = 2
    · have t (p) (hp : p ∈ fiber A s) : rep p = 0 := by
        have l := (fiber_cases (x:=p.1) (y:=p.2) hp).1
        unfold rep
        split <;> split_ifs at l <;> omega
      rw [sum_congr rfl t,sum_const_zero,k];norm_num
    have u : 4 ≤ (fiber A s).card := by
      have r := z.1
      split_ifs at r
      · exact r
      rename_i e
      exact (k (z.2 e)).elim
    have v := sum_le_card_nsmul (fiber A s) rep 1 (by intro p _;unfold rep;split <;> omega)
    rw [smul_eq_mul,mul_one] at v
    exact (Nat.add_le_add u v).trans (by omega)
  have M (p) (hp : p ∈ A.offDiag) : p.1+p.2 ∈ restricted A := mem_image_of_mem _ hp
  have t := sum_le_sum localSum
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at t
  unfold fiber at t
  have a := sum_card_fiberwise_eq_card_filter A.offDiag (restricted A) (fun p => p.1+p.2)
  rw [filter_eq_self.mpr M] at a
  rw [a,sum_fiberwise_of_maps_to M rep,offDiag_card] at t
  have v := Nat.mul_div_cancel' (Nat.even_mul_pred_self A.card).two_dvd
  rw [duplicate,card_filter,Nat.choose_two_right]
  rw [Nat.mul_sub A.card A.card 1,Nat.mul_one] at v ⊢
  unfold rep at t
  omega

theorem pair_density (δ K : ℝ) (dp : 0 < δ) (kp : 0 < K) :
    ∃ (N : ℕ) (C : ℝ), 2 ≤ N ∧ 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G),
      let n := A.card
      N ≤ n → δ*(n:ℝ)^2 ≤ ((duplicate A).card:ℝ) →
      (∀ v : G, v ≠ 0 → (((A ×ˢ A).filter fun z => z.1-z.2=v).card:ℝ) ≤
        K*Real.sqrt n/Real.log n) →
      ∃ B ⊆ A, δ*n/16 ≤ (B.card:ℝ) ∧
        let Y : Set G := {x | Word B n x}
        Y.Finite ∧ Real.log (Y.ncard:ℝ) ≤ C*Real.sqrt n := by
  obtain ⟨n,c,p,q,h⟩ := endpoint (δ/4) K (by positivity) kp
  refine ⟨n,c,p,q,?_⟩
  intro G _ _ A m l den fr
  have a : 4*((restricted A).card:ℝ)+(duplicate A).card ≤ 4*(m.choose 2:ℝ) := by
    exact_mod_cast deficit A
  obtain ⟨B,b,d,t⟩ := h G A l (by change δ/4*(m:ℝ)^2 ≤ (m.choose 2:ℝ)-_; linarith only [a,den])
    (fun v ne => by rw [diff_card]; exact fr _ ne)
  exact ⟨B,b,by linarith only [d],t⟩
end Critical
end
end Green27.Repair
#print axioms Green27.Repair.Critical.diff_card
#print axioms Green27.Repair.Critical.deficit
#print axioms Green27.Repair.Critical.pair_density
end
