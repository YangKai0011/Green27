import Green27.ExactResidual

namespace Green27.Sparse.Tab.Strict
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ}
def rectExp : ℝ := 1.499999989
def entryExp : ℝ := 0.5000000000091
theorem upperL (s : Scale n) : Cost n (L n) (0.500000000009+gap) :=
  (s.round (a:=0.500000000009) (by norm_num [alpha])).2.2
theorem lowL (s : Scale n) : Cost n (light n) (0.49999989+gap) :=
  (s.round (a:=0.49999989) (by norm_num)).2.2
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

open Field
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
namespace Residual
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
abbrev massN := w.T.D.card
theorem size_pos : 0 < w.massN := lt_of_le_of_lt (Nat.zero_le _) w.size
def misses := ((w.T.D ×ˢ w.T.D) \ w.rows).card

/-- Retain the exact factor m when normalizing the number of missing rows. -/
theorem missing_sum (s : Scale A.card) :
    (w.misses:ℝ)/w.massN ≤ 30*(A.card:ℝ)^(1-beta) := by
  have h := w.T.pool_loss w.valid w.incl w.no
  have loss : (w.T.D \ w.I).card ≤ U A.card := by
    rw [w.keep]
    refine (card_le_card ?_).trans w.loss.le
    intro x hx
    by_contra no
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,no⟩)
  have u : Cost A.card (w.T.D \ w.I).card (1-beta) := by
    refine ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr loss).trans ?_⟩
    linarith [(u_bounds s).2.2,Real.rpow_nonneg s.pos.le (1-beta)]
  have v : Cost A.card (split A.card) (0.999999+gap) :=
    (s.round (a:=0.999999) (by norm_num)).2.2
  have a := (v.up s (b:=1-beta) (by norm_num [beta,gap])).2
  have b := Real.one_le_rpow s.lt.le (show 0 ≤ 1-beta by norm_num [beta])
  rw [div_le_iff₀ (by exact_mod_cast w.size_pos)]
  have k : w.misses ≤ 10*((w.T.D \ w.I).card+1+split A.card)*w.massN := by
    exact h.trans (by unfold massN;apply le_of_eq;ring)
  refine (Nat.cast_le.mpr k).trans ?_
  push_cast
  exact mul_le_mul_of_nonneg_right (by linarith only [u.2,a,b]) (Nat.cast_nonneg _)
end Residual

namespace Residual
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)

abbrev hot := w.T.hot w.I (light A.card)

/-- With no heavy incidence either matching works. Always continuing to
an output makes the partner negative and the other leaf positive. -/
def orient (i j : ZMod p) :=
  let t := w.T.f i j
  if w.hot i t.2 ∨ w.hot j t.1 then t.swap else t
def next (i j : ZMod p) := (w.orient i j).1
def leaf (i j : ZMod p) := (w.orient i j).2

theorem oriented (i j : ZMod p) : w.T.row i j (w.next i j) (w.leaf i j) := by
  unfold next leaf orient
  dsimp only
  split
  · exact Or.inr (Prod.eta _).symm
  exact Or.inl (Prod.eta _).symm

variable {i j : ZMod p}
theorem off (h : (i,j) ∈ w.rows) : ¬w.hot i (w.leaf i j) ∧ ¬w.hot j (w.next i j) := by
  have r : w.T.row i j (w.T.f i j).1 (w.T.f i j).2 := Or.inl (Prod.eta _).symm
  have k := Table.pool_rev h
  unfold next leaf orient
  dsimp only
  split
  · rename_i or
    change ¬w.hot i (w.T.f i j).1 ∧ ¬w.hot j (w.T.f i j).2
    rcases or with a|a
    · exact ⟨fun b => Table.no_double_out h r b a,fun b => Table.no_double_in h r.flip a b⟩
    exact ⟨fun b => Table.no_double_in h r b a,fun b => Table.no_double_out k r.rev a b⟩
  · rename_i n
    exact not_or.mp n

theorem labels (h : (i,j) ∈ w.rows) :
    i ∈ w.T.D ∧ j ∈ w.T.D ∧ w.next i j ∈ w.T.D ∧ w.leaf i j ∈ w.T.D := by
  obtain ⟨a,b,_⟩ := Table.members h
  exact ⟨w.incl a,w.incl b,(w.oriented i j).out (w.incl a) (w.incl b)⟩

theorem distinct (h : (i,j) ∈ w.rows) :
    j ≠ w.next i j ∧ j ≠ w.leaf i j ∧ w.next i j ≠ w.leaf i j := by
  have e := w.oriented i j
  refine ⟨Table.all_distinct w.valid w.keep h e.flip,Table.all_distinct w.valid w.keep h e,?_⟩
  have t := (Table.members h).2.2.2.2.2
  rcases e with a|a <;> rw [a] at t
  · exact t
  exact Ne.symm t

def err (i j : ZMod p) := i+j-(w.next i j+w.leaf i j)

theorem error (h : (i,j) ∈ w.rows) : Word w.M w.height (w.err i j) := by
  obtain ⟨a,b,_⟩ := w.labels h
  exact (plain ((w.oriented i j).cost w.valid a b)).raise (by unfold height; omega)

open Observe Field
def binN := w.height * bins A.card
def fine (h : ZMod p) := ∀ u ∈ w.M, |phase h u| ≤ 1/(w.binN:ℝ)

theorem bins_ok (s : Scale A.card) : 2 ≤ w.binN :=
  (bins_pos s).trans (Nat.le_mul_of_pos_left _ w.htpos)

def labelsCode (s : Scale A.card) (N : Finset (ZMod p)) (x : ZMod p) :=
  (bin w.M w.binN (by have := w.bins_ok s; omega) x,
   bin N (bins A.card) (by have := bins_pos s; omega) x)
theorem base_fine (s : Scale A.card) {N x y} (e : w.labelsCode s N x=w.labelsCode s N y) :
    w.fine (x-y) := by
  by_cases ne : x=y
  · intro z _
    simp only [ne,sub_self,phase,zero_mul,ZMod.valMinAbs_zero,Int.cast_zero,zero_div,abs_zero]
    positivity
  exact Field.same (w.bins_ok s) ne (congrArg Prod.fst e)

end Residual
#print axioms Green27.Sparse.Tab.Strict.Residual.missing_sum
#print axioms Green27.Sparse.Tab.Strict.Residual.rectangle
#print axioms Green27.Sparse.Tab.Strict.Residual.many
end
end Green27.Sparse.Tab.Strict
