import Green27.TableBounds

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab
open Field
def side (n : ℕ) := up n (1/2-beta/32)
def fee (n : ℕ) := rounds n * (5*side n) + 8
def badExp : ℝ := 1-beta/8

theorem side_bounds {n : ℕ} (s : Scale n) :
    0 < side n ∧ Cost n (fee n) (1/2-xi) ∧
    ∀ r : ℕ, Cost n r badExp → r+1 ≤ side n ^ 2 ∧
      r*23^(rounds n) < 8*24^(rounds n) := by
  obtain ⟨p,l,u⟩ := s.round (a:=1/2-beta/32) (by norm_num [beta])
  have a := (rounds_cost s).prod
    ((s.const (by norm_num : (0:ℝ) ≤ 5) (by norm_num)).prod u s) s
  refine ⟨p,?_,?_⟩
  · unfold fee side
    push_cast
    exact a.sum (s.const (by norm_num) (by norm_num)) s (by norm_num [gap,beta,xi])
      (by norm_num [gap,xi])
  intro r h
  have z := h.sum (s.const (by norm_num : (0:ℝ) ≤ 1) (by norm_num)) s
    (d:=(1/2-beta/32)*(2:ℕ)) (by norm_num [gap,beta,badExp]) (by norm_num [gap,beta])
  have t := z.2
  rw [Real.rpow_mul_natCast s.pos.le] at t
  have v := t.trans (pow_le_pow_left₀ (Real.rpow_nonneg s.pos.le _) l 2)
  have rle := (h.up s (show badExp ≤ 1 by norm_num [badExp,beta])).2
  rw [Real.rpow_one] at rle
  exact ⟨by exact_mod_cast v,lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (show r ≤ n by exact_mod_cast rle))
    ((round_drop s).trans_le (Nat.le_mul_of_pos_left _ (by norm_num)))⟩

theorem tau_radius {n : ℕ} (s : Scale n) :
    (1/(bins n:ℝ))*8^(rounds n) < 1/32 ∧ (1/(bins n:ℝ)) ≤ 1/32 := by
  have k : (0:ℝ) < n := s.pos
  have h : (1/(bins n:ℝ))*8^(rounds n) < 1/32 := by
    unfold bins
    push_cast
    field_simp
    linarith [s.lt]
  exact ⟨h, (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))).trans h.le⟩

namespace Residual
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def height := 20 * 32^w.j

theorem htpos : 0 < w.height := by unfold height; positivity

/-- The only required approximation on the good roots is at fixed precision.
All auxiliary marks may be fixed after the bad-root set is chosen. -/
theorem close (s : Scale A.card) (nus : NoUniqueSums A)
    (G : Finset (ZMod p)) (bad : Cost A.card (w.T.D \ G).card badExp)
    (tests : ∀ N : Finset (ZMod p), N.card ≤ fee A.card →
      ∃ t : Turn (ZMod p), t.Bounded ∧ t.Small w.M (1/(↑(w.height*bins A.card:ℕ):ℝ)) ∧
       t.Small G (1/32) ∧ t.Small N (1/(bins A.card:ℝ))) : False := by
  let τ : ℝ := 1/(bins A.card:ℝ)
  let R : Regime (ZMod p) :=
    ⟨fun t => t.Bounded ∧ t.Small w.M (1/(↑(w.height*bins A.card:ℕ):ℝ)) ∧
       t.Small G (1/32),fun _ a => a.1,τ,by unfold τ; positivity⟩
  have prec {z} (h : (emptyFrame (ZMod p)).Cheap w.M (32^w.j) z) :
      R.Fine ∅ τ z := by
    intro t ok _
    exact t.word ok.1 w.htpos (by have := bins_pos s; omega) ok.2.1
      ((plain h).raise (by unfold height; omega))
  let D := w.T.D \ G
  have state : R.State A ∅ D D τ := by
    refine ⟨Subset.rfl,?_,?_,fun _ hd hn => (hn hd).elim,le_rfl⟩
    · intro z hz
      obtain ⟨i,hi,e⟩ := w.boot.st.cover z hz
      by_cases g : i ∈ G
      · left
        intro t ok sm
        have u := t.tri ok.1 (z-i) i
        rw [sub_add_cancel] at u
        exact u.trans (by linarith only [prec e t ok sm,ok.2.2 i g,
          show τ ≤ 1/32 from (tau_radius s).2])
      exact Or.inr ⟨i,mem_sdiff.mpr ⟨hi,g⟩,prec e⟩
    intro d hd
    obtain ⟨z,hz,e⟩ := w.boot.st.supports _ (mem_sdiff.mp hd).1
    exact ⟨z,hz,prec e⟩
  obtain ⟨pos,_,bd⟩ := side_bounds s
  obtain ⟨cap,lim⟩ := bd _ bad
  refine state.finish nus pos (rounds A.card) cap lim (tau_radius s).1 ?_
  intro N b
  obtain ⟨t,std,a,c,d⟩ := tests N (by simpa [fee] using b)
  exact ⟨t,⟨std,a,c⟩,d⟩

end Residual
end Tab
end
#print axioms Tab.Residual.close

noncomputable section
namespace Tab.Residual
open Field
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)

theorem fee_bound (s : Scale A.card) {N : Finset (ZMod p)}
    (b : N.card ≤ fee A.card) :
    (w.M.card:ℝ)*Real.log (↑(w.height*bins A.card:ℕ):ℝ) +
      (N.card:ℝ)*Real.log (bins A.card) ≤ 2*Real.sqrt A.card := by
  have c := s.const (by norm_num : (0:ℝ) ≤ 1000) (by norm_num)
  have a : FineBounds A.card w.M.card 0 w.height 1 1000 :=
    by simpa [height] using w.boot.fine s (P:=∅) (by simp)
  have x := (c.prod (s.npow (1/2-alpha+beta)) s).smaller (Nat.cast_nonneg _) a.1
  have l := (c.prod (s.npow beta) s).smaller
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ w.height from w.htpos)))
    ((Real.log_le_iff_le_exp (by exact_mod_cast w.htpos)).mpr a.2.2.1)
  have y := (side_bounds s).2.1.smaller (Nat.cast_nonneg _) (Nat.cast_le.mpr b)
  have d := log_d_cost s
  have z := l.sum d s (d:=beta+2*gap) (by norm_num [beta,gap]) (by norm_num [beta,gap])
  have u := ((x.prod z s).up s (b:=1/2) (by norm_num [gap,beta,alpha])).2
  have v := ((y.prod d s).up s (b:=1/2) (by norm_num [gap,xi])).2
  rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast w.htpos.ne')
    (by exact_mod_cast (show bins A.card ≠ 0 by have := bins_pos s; omega)),
    Real.sqrt_eq_rpow]
  linarith only [u,v]

/-- If all roots are exceptional, no decoding or tree estimate is needed. -/
theorem many (s : Scale A.card) (nus : NoUniqueSums A)
    (large : (3+4*Real.log 128)*Real.sqrt A.card < Real.log p) :
    (A.card:ℝ)^(1-beta/2) < w.T.D.card := by
  by_contra! h
  have b : Cost A.card w.T.D.card (1-beta/2) := ⟨by positivity,h⟩
  apply w.close s nus ∅ (by simpa using b.up s (b:=badExp) (by norm_num [beta,badExp]))
  intro N hn
  have hd := bins_pos s
  have hp := w.htpos
  have room := w.fee_bound s hn
  obtain ⟨t,std,sm,sn,_,_⟩ := Field.price w.M N ∅ ∅
    (a:=w.height*bins A.card) (by nlinarith) hd
    (show 2 ≤ 2 by decide) (show 2 ≤ 2 by decide) (by
      simp only [card_empty,Nat.cast_zero,zero_mul,add_zero]
      refine room.trans_lt (lt_of_le_of_lt ?_ large)
      exact mul_le_mul_of_nonneg_right (by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 128)]) (Real.sqrt_nonneg _))
  exact ⟨t,std,sm,fun _ hz => (notMem_empty _ hz).elim,sn⟩
end Tab.Residual
end
#print axioms Tab.Residual.fee_bound
#print axioms Tab.Residual.many

end Green27.Sparse
