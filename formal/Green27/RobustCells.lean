import Green27.RobustNet

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable (g : System V E) (s : Signs V E)
def factor (r : ℕ) := (1+2*nV V)^count g s r
theorem halve {r : ℕ} {δ t : ℝ} {w : Coeff V E} {S : Set (V → ℂ)}
    (m : 0 < nV V) (loss : ∀ i, g.loss i=0)
    (dp : 0 ≤ δ) (smallδ : 4^r*(8*δ) ≤ 1/8)
    (sat : ∀ z ∈ S, sparse g s w δ z)
    (p : 0 < t) (q : t ≤ 1/32) (ne : S.Nonempty)
    (close : ∀ z ∈ S, ∀ y ∈ S, near t z y) :
    Cells S (factor g s r) (near (t/2)) := by
  obtain ⟨T,h,k⟩ := predict g s r p m
  obtain ⟨b,hb⟩ := ne
  let A := (op g s)^r
  let group (u : V → ℝ) := {z | z ∈ S ∧ ∃ v : V → ℝ,
    (∀ i, circle (v i)=z i/b i) ∧ ∀ i, |v i-A u i| ≤ t/4}
  refine ⟨T.image group,?_,?_,?_⟩
  · unfold factor nV
    exact_mod_cast card_image_le.trans h
  · intro z hz
    obtain ⟨v,c,e⟩ := close z hz b hb
    obtain ⟨u,hu,l⟩ := k v c
    refine ⟨_,mem_image_of_mem group hu,hz,v,e,fun i => ?_⟩
    have a := iter_error g s (by positivity : 0 ≤ 8*δ*t)
      (residual g s loss (sat _ hz) (sat _ hb) v c p.le q e) r i
    refine (abs_sub_le _ (A v i) _).trans ?_
    unfold A
    linarith only [a,l i,mul_le_mul_of_nonneg_right smallδ p.le]
  intro U hU
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hU
  refine ⟨fun _ z => z.1,?_⟩
  rintro z ⟨_,v,cv,pv⟩ y ⟨_,a,ca,pa⟩
  refine ⟨v-a,fun i => ?_,fun i => ?_⟩
  · rw [Pi.sub_apply]
    refine (abs_sub_le _ (A u i) _).trans ?_
    rw [abs_sub_comm (A u i)]
    linarith only [pv i,pa i]
  rw [Pi.sub_apply,circle_sub,cv,ca,div_div_div_cancel_right₀ (nz ((sat _ hb).1 _))]

theorem subdivision {r : ℕ} {δ c : ℝ} {w : Coeff V E} {S : Set (V → ℂ)}
    (m : 0 < nV V) (loss : ∀ i, g.loss i=0)
    (dp : 0 ≤ δ) (smallδ : 4^r*(8*δ) ≤ 1/8)
    (sat : ∀ z ∈ S, sparse g s w δ z)
    (init : Cells S c (near (1/32))) (n : ℕ) :
    Cells S (c*factor g s r^n) (near ((1/32)/2^n)) := by
  induction n with
  | zero => simpa using init
  | succ n ih =>
    rw [pow_succ,pow_succ,← mul_assoc,← div_div]
    apply ih.refine (by unfold factor nV;positivity)
    intro U sub ne e
    apply halve g s m loss dp smallδ (fun _ h => sat _ (sub h)) (by positivity) _ ne e
    exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

theorem tiny_chord {t : ℝ} {z y : V → ℂ} (hy : UnitPhase y) (h : near t z y) (i : V) :
    ‖z i-y i‖ ≤ 8*t := by
  obtain ⟨v,b,e⟩ := h
  have R := chord (v i)
  rw [e,div_sub_one (nz (hy i)),norm_div,hy i,div_one] at R
  have k := Real.abs_sin_le_abs (x:=Real.pi*v i)
  rw [abs_mul,abs_of_pos Real.pi_pos] at k
  nlinarith [b i,Real.pi_lt_four,abs_nonneg (v i)]

theorem cardinal {S : Set (V → ℂ)} {c t ξ : ℝ} (a : Cells S c (near t))
    (p : 8*t < ξ) (unit : ∀ z ∈ S, UnitPhase z)
    (sep : ∀ z ∈ S, ∀ y ∈ S, z ≠ y → ∃ i, ξ ≤ ‖z i-y i‖) :
    S.Finite ∧ (S.ncard:ℝ) ≤ c := by
  obtain ⟨n,l,f,k⟩ := a.partition
  have inj : Function.Injective f := by
    intro z y e
    apply Subtype.ext
    by_contra d
    obtain ⟨i,hi⟩ := sep _ z.property _ y.property d
    exact p.not_ge (hi.trans (tiny_chord (unit _ y.property) (k _ _ e) i))
  haveI := Finite.of_injective _ inj
  refine ⟨Set.finite_coe_iff.mp this,?_⟩
  have b := Nat.card_le_card_of_injective f inj
  rw [Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_fin] at b
  exact (Nat.cast_le.mpr b).trans l
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.halve
#print axioms Green27.Repair.Robust.subdivision
#print axioms Green27.Repair.Robust.cardinal

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable (g : System V E) (s : Signs V E)
theorem approximate {δ ε : ℝ} {w : Coeff V E} {z : V → ℂ} (h : sparse g s w δ z)
    (k : 2*δ ≤ ε) : g.approximate s w z ε := by
  refine ⟨h.1,fun i => ?_⟩
  have t := mul_le_mul_of_nonneg_left (h.2 i) (show (0:ℝ) ≤ 2 by norm_num)
  rw [← Law.scale] at t
  refine le_trans ((g.draw i).mono ?_) (t.trans k)
  intro j
  unfold flag
  split
  · rename_i e;rw [e];simp
  refine (norm_sub_le _ _).trans ?_
  have hz (i) := h.1 i
  simp only [rhs,norm_mul,w.unit,sg_norm,hz];norm_num

theorem coarse_cells (a : Parameters) (sp : g.Spreading a.B a.σ a.τ a.r)
    {c δ : ℝ} (loss : ∀ i, g.loss i=0)
    (pack : g.Pack a.r (a.L V) a.Δ c) (ok : nV V^(-a.Δ/8) ≤ 1/16)
    (bd : 2*δ ≤ (1/16)/(16*(tests a.r (a.L V):ℝ)))
    {w : Coeff V E} {S : Set (V → ℂ)} (sat : ∀ z ∈ S, sparse g s w δ z) :
    Cells S (Real.exp (c*Real.sqrt (nV V))) (near (1/32)) := by
  have u : Cells S (Real.exp (c*Real.sqrt (nV V))) (closeOn univ) := by
    apply net S (fun x y => ∀ i, ‖x i-y i‖ < 1/16)
      (fun x y t i => by rw [norm_sub_rev];exact t i) (fun _ _ => by norm_num)
    · intro T ht q
      have z := pack (1/16) ok (by norm_num) s w T
        (fun z hz => approximate g s (sat z (ht hz)) bd) (by
          intro x hx y hy n
          have l := q _ hx _ hy n
          push Not at l
          obtain ⟨i,h⟩ := l
          rw [g.all_roots (by linarith [a.hb]) sp.cols _ _ loss]
          exact ⟨i,mem_univ _,h⟩)
      simpa using z.2
    intro x y z h k i _
    linarith [norm_sub_le_norm_sub_add_norm_sub (x i) (z i) (y i),
      h i,k i,norm_sub_rev (y i) (z i)]
  obtain ⟨T,h,cv,H⟩ := u
  refine ⟨T,h,cv,fun U hU => ⟨(H U hU).1,?_⟩⟩
  intro x hx y hy
  exact small (sat x ((H U hU).1 hx)).1 (sat y ((H U hU).1 hy)).1
    (fun i => (H U hU).2 x hx y hy i (mem_univ i))

theorem half_log : (1:ℝ)/2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<(2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h;linarith

def depth (ξ : ℝ) := ⌈2*Real.log (2/ξ)⌉₊
theorem depth_ok {ξ : ℝ} (p : 0 < ξ) (u : ξ ≤ 1) :
    8*((1/32)/2^depth ξ) < ξ ∧ (depth ξ:ℝ) ≤ 4*Real.log (2/ξ) := by
  have l : 1/2 ≤ Real.log (2/ξ) :=
    half_log.trans (Real.log_le_log (by norm_num) ((le_div_iff₀ p).mpr (by linarith)))
  have e : 2*Real.log (2/ξ) ≤ (depth ξ:ℝ) := Nat.le_ceil _
  have y : 2/ξ ≤ (2:ℝ)^depth ξ := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow]
    nlinarith [half_log,Nat.cast_nonneg (depth ξ) (α:=ℝ)]
  refine ⟨?_,?_⟩
  · rw [div_le_iff₀ p] at y
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith
  unfold depth
  linarith [Nat.ceil_lt_add_one (by linarith : (0:ℝ) ≤ 2*Real.log (2/ξ))]
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.coarse_cells
#print axioms Green27.Repair.Robust.depth_ok
