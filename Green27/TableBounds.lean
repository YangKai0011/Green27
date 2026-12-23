import Green27.TableStage

namespace Green27.Sparse
open Finset

noncomputable section
theorem Cost.smaller {n : ℕ} {a x y : ℝ} (c : Cost n x a)
    (pos : 0 ≤ y) (small : y ≤ x) : Cost n y a := ⟨pos,small.trans c.2⟩

namespace Tab
variable {n : ℕ}

def r₀ (n : ℕ) := up n 0.00000007
def q₀ (n : ℕ) := up n 0.00000003
def cutExp : ℝ := 0.500000001
def rectExp : ℝ := 1.49999999
def entryExp : ℝ := 0.50000000005
def lossExp : ℝ := 2-0.8*beta

theorem upperL (s : Scale n) : Cost n (L n) (1/2+4*alpha+gap) :=
  (s.round (a:=1/2+4*alpha) (by norm_num [alpha])).2.2
theorem lowL (s : Scale n) : Cost n (light n) (0.4999999+gap) :=
  (s.round (a:=0.4999999) (by norm_num)).2.2
theorem inv_size (s : Scale n) : (n:ℝ)^((1:ℝ)-2*beta) ≤ U n := by
  have b := (u_bounds s).2.1
  have c := s.const (by norm_num : (0:ℝ) ≤ 10) (by norm_num)
  apply le_trans _ b
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<10)]
  exact (((s.npow (1-2*beta)).prod c s).up s (by norm_num [beta,gap])).2

theorem arithmetic {m x y : ℕ} (s : Scale n) (hm : m ≤ n)
    (hx : Cost n x cutExp) (hy : Cost n y cutExp) :
    Cost n ((x*y*light n + m*((r₀ n*2)*(2+light n)) +
       L n*((x+y)/q₀ n)*(2*x) : ℕ) : ℝ) rectExp := by
  have pos := (s.round (a:=0.00000003) (by norm_num)).1
  have low := (s.round (a:=0.00000003) (by norm_num)).2.1
  have two := s.const (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have m' : Cost n m 1 := ⟨Nat.cast_nonneg _,by simpa using (Nat.cast_le (α:=ℝ)).mpr hm⟩
  have r : Cost n (r₀ n) (0.00000007+gap) :=
    (s.round (a:=0.00000007) (by norm_num)).2.2
  have uv := (hx.prod hy s).prod (lowL s) s
  have sum := two.sum (lowL s) s (d:=0.499999901) (by norm_num [gap]) (by norm_num [gap])
  have mpart := m'.prod ((r.prod two s).prod sum s) s
  have div : (↑((x+y)/q₀ n:ℕ):ℝ) ≤ ((x:ℝ)+y)/(q₀ n:ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast (show 0<q₀ n from pos))]
    exact_mod_cast Nat.div_mul_le_self (x+y) (q₀ n)
  have u := (hx.sum hy s (d:=cutExp+gap) le_rfl le_rfl).over s low
  have part := ((upperL s).prod (u.smaller (Nat.cast_nonneg _) div) s).prod (two.prod hx s) s
  have first := uv.sum mpart s (d:=1.49999998)
    (by norm_num [gap,cutExp]) (by norm_num [gap])
  have all := first.sum part s (d:=rectExp) (by norm_num [gap,rectExp])
    (by norm_num [gap,rectExp,cutExp,alpha])
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  exact all

variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
namespace Residual
variable (w : Residual A)

def rows := w.T.pool w.I (light A.card)
theorem incl : w.I ⊆ w.T.D := by rw [w.keep]; exact sdiff_subset
theorem bounds (s : Scale A.card) :
    (A.card:ℝ)^((1:ℝ)-2*beta) ≤ w.T.D.card ∧ w.T.D.card ≤ A.card :=
  ⟨(inv_size s).trans (Nat.cast_le.mpr w.size.le),(w.boot.limit s).1⟩

theorem missing (s : Scale A.card) :
    Cost A.card (((w.T.D ×ˢ w.T.D) \ w.rows).card) lossExp := by
  have h := w.T.pool_loss w.valid w.incl w.no
  have loss : (w.T.D \ w.I).card ≤ U A.card := by
    rw [w.keep]
    have sub : w.T.D \ (w.T.D \ touched (emptyFrame _) w.M w.T.D w.N (32^w.j)) ⊆
        touched (emptyFrame _) w.M w.T.D w.N (32^w.j) := by
      intro x hx
      by_contra no
      exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,no⟩)
    exact (card_le_card sub).trans w.loss.le
  have m : Cost A.card w.T.D.card 1 :=
    ⟨Nat.cast_nonneg _,by simpa using (Nat.cast_le (α:=ℝ)).mpr (w.bounds s).2⟩
  have u : Cost A.card (w.T.D \ w.I).card (1-beta) := by
    refine ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr loss).trans ?_⟩
    linarith [(u_bounds s).2.2, Real.rpow_nonneg s.pos.le (1-beta)]
  have b : Cost A.card (split A.card) (0.999999+gap) :=
    (s.round (a:=0.999999) (by norm_num)).2.2
  have z := (m.prod u s).sum m s (d:=2-beta+gap)
    (by norm_num [gap,beta]) (by norm_num [gap,beta])
  have y := z.sum (m.prod b s) s (d:=2-beta+2*gap)
    (by norm_num [gap,beta]) (by norm_num [gap,beta])
  have t := ((s.const (by norm_num : (0:ℝ) ≤ 10) (by norm_num)).prod y s).up s
    (b:=lossExp) (by norm_num [gap,beta,lossExp])
  exact t.smaller (Nat.cast_nonneg _) (by exact_mod_cast h)

theorem entry (s : Scale A.card) {i} (hi : i ∈ w.I) (u) :
    Cost A.card (w.T.col w.I i u).card entryExp := by
  have limit : (w.T.col w.I i u).card ≤ 2 * L A.card := by
    rw [w.keep] at hi ⊢
    exact w.T.cap_col w.valid w.sat w.boot.st.pos i hi u
  have h := ((s.const (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).prod (upperL s) s).up s
    (b:=entryExp) (by norm_num [gap,alpha,entryExp])
  exact h.smaller (Nat.cast_nonneg _) (by exact_mod_cast limit)

theorem rectangle (s : Scale A.card) (Y W : Finset (ZMod p))
    (hy : Cost A.card Y.card cutExp) (hw : Cost A.card W.card cutExp) :
    Cost A.card (↑(∑ i ∈ Y, ∑ u ∈ W, (w.T.linkSet w.I (light A.card) i u).card):ℝ)
      rectExp := by
  have q := s.round (a:=0.00000003) (by norm_num)
  have k := s.round (a:=0.00000007) (by norm_num)
  have room : (w.T.D.card:ℝ)*q₀ A.card <
      Real.exp ((r₀ A.card:ℝ)/(q₀ A.card:ℝ)^2) :=
    Extend.room_gen s (Nat.cast_le.mpr (w.bounds s).2) q.1 q.2.2 (by norm_num [gap]) k.2.1
      (by norm_num [gap])
  have h := Table.cut (l:=light A.card) w.valid w.keep w.sat w.boot.st.pos Y W q.1 room
  exact (arithmetic s (w.bounds s).2 hy hw).smaller (Nat.cast_nonneg _) (Nat.cast_le.mpr h)

end Residual
end Tab
end
#print axioms Tab.Residual.rectangle
#print axioms Tab.Residual.missing

end Green27.Sparse
