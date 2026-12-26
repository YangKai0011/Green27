import Green27.RectBudget

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Rows
variable (T : Rows V E)
def signs (V E : Type) : Signs V E :=
  ⟨fun _ _ => false, fun _ _ => true, fun _ _ => false⟩

def fits (w : E → ℂ) (δ : ℝ) (z : V → ℂ) :=
  UnitPhase z ∧ ∀ e, ‖z (T.l e)*z (T.r e)-w e*z (T.u e)*z (T.v e)‖ ≤ δ

theorem products {z : V → ℂ} {x e} (h : T.src e x) :
    z x*z (T.partner x e) = z (T.l e)*z (T.r e) ∧
    z (T.follow x e)*z (T.other x e) = z (T.u e)*z (T.v e) := by
  obtain ⟨a,b⟩ := T.oriented h
  have n := (T.four e).1
  constructor
  · rcases h with rfl|rfl <;> simp [partner,n.symm,mul_comm]
  simp only [follow,other,first,second]
  split_ifs <;> ring

theorem fit_approx {w : E → ℂ} (unit : ∀ e, ‖w e‖=1) {δ : ℝ} (p : 0 ≤ δ)
    {z} (h : T.fits w δ z) :
    T.sys.approximate (signs V E) (⟨fun _ e => w e,fun _ e => unit e⟩) z δ := by
  refine ⟨h.1,fun i => ?_⟩
  let f := T.sys.rhs (signs V E) (⟨fun _ e => w e,fun _ e => unit e⟩) z i
  refine le_trans ?_ (const_le (T.sys.draw i) p)
  rw [draw_eq,draw_eq]
  apply sum_le_sum
  intro e _
  by_cases m : T.src e i
  · apply mul_le_mul_of_nonneg_left _ (T.sys.nonneg _ _)
    obtain ⟨a,b⟩ := T.products (z:=z) m
    have c : (z i-f e)*z (T.partner i e) =
        z (T.l e)*z (T.r e)-w e*z (T.u e)*z (T.v e) := by
      have k := Complex.mul_conj (z (T.partner i e))
      rw [Complex.normSq_eq_norm_sq,h.1,one_pow,Complex.ofReal_one] at k
      change (z i-w e*z (T.follow i e)*conj (z (T.partner i e))*z (T.other i e))*z (T.partner i e) = _
      rw [sub_mul,a,show
        w e*z (T.follow i e)*conj (z (T.partner i e))*z (T.other i e)*z (T.partner i e)=
          w e*(z (T.follow i e)*z (T.other i e))*(z (T.partner i e)*conj (z (T.partner i e))) by ring,
        k,mul_one,b,mul_assoc]
    have t := congrArg norm c
    rw [norm_mul,h.1,mul_one] at t
    exact t.le.trans (h.2 e)
  simp [sys,prob,bit,m]

def Packs (a : Parameters) (C : ℝ) :=
  ∀ w : E → ℂ, (∀ e, ‖w e‖=1) → ∀ S : Set (V → ℂ),
    (∀ z ∈ S, T.fits w (tolerance a (nV V)) z) →
    (∀ z ∈ S, ∀ y ∈ S, z≠y → ∃ i ∈ T.sys.roots a.r (a.L V), scale a (nV V) ≤ ‖z i-y i‖) →
    S.Finite ∧ (S.ncard:ℝ) ≤ Real.exp (C*Real.sqrt (nV V))

theorem from_pack (a : Parameters) {C : ℝ} (h : a.ready (nV V))
    (b : T.sys.Pack a.r (a.L V) a.Δ C) : T.Packs a C := by
  intro w u S fit sep
  obtain ⟨e,l,c⟩ := sizes a h
  refine b _ le_rfl l (signs V E) ⟨fun _ e => w e,fun _ e => u e⟩ S ?_ sep
  intro z hz
  have t := T.fit_approx u (Real.rpow_nonneg h.1.pos.le _) (fit _ hz)
  exact ⟨t.1,fun i => (t.2 i).trans c⟩
end Rows

theorem table_packing (d : Data) (μ : ℝ) (p : 0 < μ) (K : ℝ) (kp : 0 < K) :
    let a := d.chosen μ p
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E]
      (T : Rows V E), N ≤ Fintype.card V → T.Bounds d → T.missing ≤ K*nV V^(2-μ) →
      ((univ \ T.sys.roots a.r (a.L V)).card:ℝ) ≤ lossCost a K μ*nV V^(1-μ/2) ∧ T.Packs a C := by
  intro a
  obtain ⟨N,b⟩ := criterion d
  obtain ⟨n,h⟩ := a.threshold
  obtain ⟨k,_,_,C,_,_,cp,pack⟩ := repair_tree a
  refine ⟨N+n+k,C,cp,?_⟩
  intro V E _ _ _ T l u z
  have s : T.sys.Spreading a.B a.σ a.τ a.r := (b V E T (by omega) u).2.1
  have ready := h (Fintype.card V) (by omega)
  exact ⟨exceptional p kp (d.slow _ p) T s ready.1.one z,
    T.from_pack a ready (pack V E T.sys (by omega) s).2.2.2⟩
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Rows.fit_approx
#print axioms Green27.Repair.Rectangle.table_packing
