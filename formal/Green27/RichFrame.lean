import Green27.FineGroup
import Green27.RichChoose

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
namespace Selected
open System
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
structure Frame (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] where
  star : V → Finset E
  y : V → E → V
  u : V → E → V
  v : V → E → V
  distinct : ∀ x, ∀ e ∈ star x,
    x ≠ y x e ∧ x ≠ u x e ∧ x ≠ v x e ∧ y x e ≠ u x e ∧ y x e ≠ v x e ∧ u x e ≠ v x e
  mirror : ∀ x, ∀ e ∈ star x, e ∈ star (y x e) ∧ y (y x e) e=x ∧
    u (y x e) e = u x e ∧ v (y x e) e = v x e
  across : ∀ x, ∀ e ∈ star x, e ∈ star (u x e) ∧ y (u x e) e=v x e
  arity : ∀ e, (univ.filter fun x => e ∈ star x).card ≤ 4
  twice : ∀ x z, ((star x).filter fun e => y x e=z).card ≤ 2
end Selected
namespace Selected
open System
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
namespace Frame
variable (f : Frame V E)

def prob (x : V) (e : E) : ℝ := if e ∈ f.star x then 1/(f.star x).card else 0
theorem sum_prob (x : V) : ∑ e, f.prob x e = if (f.star x).Nonempty then 1 else 0 := by
  simp only [prob,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  split
  · rename_i h
    exact mul_one_div_cancel (by exact_mod_cast (card_pos.mpr h).ne')
  rename_i h
  simp [not_nonempty_iff_eq_empty.mp h]

def sys : System V E where
  y := f.y
  u := f.u
  v := f.v
  p := f.prob
  nonneg := by intro x e;unfold prob;split <;> positivity
  bound := by intro x;rw [sum_prob];split <;> norm_num
  distinct := fun x e n => f.distinct x e (by by_contra k;exact n (if_neg k))

def minimum (L : ℝ) := ∀ x, L ≤ ((f.star x).card:ℝ)
def bounded (R : ℕ) := ∀ x z, ((f.star x).filter (fun e => f.u x e=z ∨ f.v x e=z)).card ≤ 2*R

theorem no_loss {L : ℝ} (p : 0 < L) (h : f.minimum L) (x) : f.sys.loss x=0 := by
  have n : (f.star x).Nonempty := card_pos.mp (by exact_mod_cast (p.trans_le (h x)))
  change 1-∑ e, f.prob x e*1=0
  simp only [mul_one,sum_prob,if_pos n,sub_self]

theorem degree_cap (x) : (f.star x).card ≤ 2*Fintype.card V := by
  rw [← card_univ]
  exact card_le_mul_card_image_of_maps_to (f:=f.y x) (fun _ _ => mem_univ _) 2 (fun z _ => f.twice x z)

theorem prob_cap {L : ℝ} (p : 0 < L) (h : f.minimum L) (x e) : f.prob x e ≤ 1/L := by
  unfold prob
  split
  · exact one_div_le_one_div_of_le p (h x)
  positivity

theorem event {L : ℝ} (p : 0 < L) (h : f.minimum L)
    (x : V) (P : E → Prop) [DecidablePred P] (F : E → ℝ)
    (e : ∀ j ∈ f.star x, F j ≤ if P j then 1 else 0) :
    (f.sys.draw x).E F ≤ ((f.star x).filter P).card * (1/L) := by
  rw [draw_eq,← nsmul_eq_mul,← sum_const, sum_filter]
  change ∑ j, f.prob x j*F j ≤ _
  rw [← sum_subset (subset_univ (f.star x)) (f:=fun j => f.prob x j*F j)
    (fun j _ n => by simp [prob,n])]
  apply sum_le_sum
  intro j hj
  have t := mul_le_mul_of_nonneg_left (e j hj) (show 0 ≤ f.prob x j from f.sys.nonneg _ _)
  split_ifs at t ⊢
  · rw [mul_one] at t
    exact t.trans (f.prob_cap p h x j)
  simpa using t
end Frame
end Selected

namespace Selected
open System
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
namespace Frame
variable (f : Frame V E)
theorem total {L : ℝ} (p : 0 < L) (h : f.minimum L)
    (T : Finset E) (F : V → E → ℝ)
    (e : ∀ x j, j ∈ f.star x → F x j ≤ if j ∈ T then 1 else 0) :
    (∑ x, (f.sys.draw x).E (F x)) ≤ 4*(T.card:ℝ)*(1/L) := by
  have q (x) := f.event p h x (fun j => j ∈ T) (F x) (fun j m => e x j m)
  refine (sum_le_sum (s:=univ) (fun x _ => q x)).trans ?_
  rw [← sum_mul,← Nat.cast_sum]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have r (x) : (f.star x).filter (fun j => j ∈ T) = T.filter (fun j => j ∈ f.star x) := by
    ext; simp [and_comm]
  simp_rw [r,card_filter]
  rw [sum_comm]
  have t := sum_le_sum (s:=T) (fun j _ => f.arity j)
  rw [sum_const,smul_eq_mul,mul_comm] at t
  simp only [card_filter] at t
  exact_mod_cast t

theorem graph_cap {L : ℝ} (p : 0 < L) (h : f.minimum L)
    (b : Bool) (x : V) (P : V → V → Prop) [DecidableRel P] :
    f.sys.graph b x (fun i j => if P i j then 1 else 0) ≤
      ((f.star x).filter fun j => P (f.u x j) (f.v x j)).card * (1/L) := by
  cases b with
  | true => exact f.event p h x _ _ (fun _ _ => le_rfl)
  | false =>
    simp only [graph,Bool.false_eq_true,if_false,draw_eq,sys]
    rw [sum_comm,← nsmul_eq_mul,← sum_const,sum_filter]
    let F (j : E) (i : V) := f.prob i j *
      (if f.y i j = x then if P (f.u i j) (f.v i j) then (1:ℝ) else 0 else 0)
    have z (j i) (m : j ∈ f.star i) (t : f.y i j=x) :
        j ∈ f.star x ∧ f.y x j=i ∧ f.u x j=f.u i j ∧ f.v x j=f.v i j := t ▸ f.mirror i j m
    have vanish (j i) (n : j ∉ f.star x ∨ i ≠ f.y x j) : F j i=0 := by
      by_cases m : j ∈ f.star i
      · have u : f.y i j ≠ x := by
          intro t
          obtain ⟨a,r,_⟩ := z j i m t
          exact n.elim (fun l => l a) (fun l => l r.symm)
        simp [F,u]
      simp [F,prob,m]
    change (∑ j, ∑ i, F j i) ≤ _
    rw [← sum_subset (subset_univ (f.star x)) (f:=fun j => ∑ i, F j i) (fun j _ n =>
      sum_eq_zero (fun i _ => vanish j i (.inl n)))]
    apply sum_le_sum
    intro j m
    rw [sum_eq_single_of_mem (f.y x j) (mem_univ _) (fun i _ n => vanish j i (.inr n))]
    obtain ⟨_,a,r,t⟩ := f.mirror x j m
    unfold F
    rw [if_pos a,r,t]
    split
    · rw [mul_one];exact f.prob_cap p h _ _
    simp

def seenAt (x z : V) (j : E) : ℝ :=
  (if z=f.y x j then 1 else 0)+(if z=f.u x j then 1 else 0)+(if z=f.v x j then 1 else 0)
theorem seen_cap (x z : V) (j : E) (m : j ∈ f.star x) :
    f.seenAt x z j ≤ if j ∈ f.star z then 1 else 0 := by
  have a := (f.mirror x j m).1
  obtain ⟨b,h⟩ := f.across x j m
  have c := (f.mirror _ _ b).1
  rw [h] at c
  obtain ⟨_,_,_,s,t,u⟩ := f.distinct x j m
  unfold seenAt
  split_ifs <;> norm_num <;> grind

theorem columns {L : ℝ} (p : 0 < L) (h : f.minimum L) (z) :
    ∑ x, f.sys.matrix x z ≤ 8*nV V*(1/L) := by
  refine (f.total p h (f.star z) (fun x => f.seenAt x z) (fun x j => f.seen_cap x z j)).trans ?_
  have k : ((f.star z).card:ℝ) ≤ 2*nV V := by unfold nV;exact_mod_cast f.degree_cap z
  exact mul_le_mul_of_nonneg_right (by linarith only [k]) (by positivity)
end Frame
end Selected

namespace Selected
open System
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
namespace Frame
variable (f : Frame V E)
theorem leaves_side (x z w : V) (j : E) (m : j ∈ f.star x)
    (e : f.u x j=z ∧ f.v x j=w ∨ f.u x j=w ∧ f.v x j=z) :
    j ∈ (f.star z).filter fun e => f.y z e=w := by
  obtain ⟨b,h⟩ := f.across x j m
  obtain ⟨u,v,_⟩ := f.mirror _ _ b
  rw [h] at u v
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact mem_filter.mpr ⟨b,h⟩
  exact mem_filter.mpr ⟨u,v⟩

theorem pair_cap {L : ℝ} (p : 0 < L) (h : f.minimum L) (z w) :
    f.sys.global z w ≤ 8*(1/L) := by
  let T := (f.star z).filter fun e => f.y z e=w
  have a (x j) (m : j ∈ f.star x) :
      pairTest z w (f.u x j) (f.v x j) ≤ if j ∈ T then 1 else 0 := by
    unfold pairTest
    split
    · rename_i e;rw [if_pos (f.leaves_side x z w j m e)]
    split <;> norm_num
  refine (f.total p h T _ a).trans ?_
  have k : (T.card:ℝ) ≤ 2 := by exact_mod_cast f.twice z w
  exact mul_le_mul_of_nonneg_right (by linarith only [k]) (by positivity)

theorem edge_cap {L : ℝ} (p : 0 < L) (h : f.minimum L) (b x z w) :
    f.sys.graph b x (pairTest z w) ≤ 2*(1/L) := by
  refine (f.graph_cap p h b x (fun i j => i=z ∧ j=w ∨ i=w ∧ j=z)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  norm_cast
  refine (card_le_card ?_).trans (f.twice z w)
  intro j hj
  exact f.leaves_side x z w j (mem_filter.mp hj).1 (mem_filter.mp hj).2

theorem local_cap {L : ℝ} (p : 0 < L) (h : f.minimum L) {R} (u : f.bounded R) (b x z) :
    f.sys.degree b x z ≤ (2*(R:ℝ))*(1/L) := by
  refine (f.graph_cap p h b x (fun i j => i=z ∨ j=z)).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast u x z) (by positivity)

theorem entry_cap {L : ℝ} (p : 0 < L) (h : f.minimum L) {R} (u : f.bounded R) (x z) :
    f.sys.matrix x z ≤ (2+2*(R:ℝ))*(1/L) := by
  let a := (f.star x).filter (fun e => f.y x e=z)
  let b := (f.star x).filter (fun e => f.u x e=z ∨ f.v x e=z)
  have q (j) (m : j ∈ f.star x) : f.seenAt x z j ≤ if j ∈ a ∪ b then 1 else 0 := by
    by_cases k : j ∈ a ∪ b
    · rw [if_pos k]
      exact (f.seen_cap _ _ _ m).trans (by split <;> norm_num)
    simp only [a,b,mem_union,mem_filter,m,true_and,not_or] at k
    simp [seenAt,Ne.symm k.1,Ne.symm k.2.1,Ne.symm k.2.2]
    split <;> norm_num
  refine (f.event p h x (fun j => j ∈ a ∪ b) _ q).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have t : (f.star x).filter (fun j => j ∈ a ∪ b) ⊆ a ∪ b := fun j m => (mem_filter.mp m).2
  exact_mod_cast (card_le_card t).trans ((card_union_le _ _).trans (Nat.add_le_add (f.twice x z) (u x z)))
end Frame
end Selected

namespace Selected
open System
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
namespace Frame
variable (f : Frame V E)
theorem spread {δ σ K n : ℝ} (p : 0 < δ) (k : 1 ≤ K) (s : 0 < σ) (sp : σ ≤ 1/2)
    (m : 1 ≤ nV V) (mn : nV V ≤ n)
    (l : f.minimum (δ*n/4)) {R : ℕ} (t : f.bounded R) (up : (R:ℝ) ≤ K*n^(1/2-σ)) :
    f.sys.Spreading (32*K/δ) σ 0 1 := by
  have mp : 0 < nV V := by linarith
  have np := mp.trans_le mn
  have pp : 0 < δ*n/4 := by positivity
  have kp : 0 < K := by linarith
  let B := 32*K/δ
  have bp : 0 < B := by unfold B;positivity
  have sn : 1 ≤ K*n^(1/2-σ) := one_le_mul_of_one_le_of_one_le k
    (Real.one_le_rpow (m.trans mn) (by linarith))
  have common {u : ℝ} (v : u ≤ 8*(K*n^(1/2-σ))) :
      u*(1/(δ*n/4)) ≤ B*nV V^(-1/2-σ) := by
    refine (mul_le_mul_of_nonneg_right v (by positivity)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos mp mn (show -(1:ℝ)/2-σ ≤ 0 by linarith)) bp.le)
    rw [show (1/2:ℝ)-σ=(-1/2-σ)+1 by ring,Real.rpow_add_one np.ne']
    unfold B
    exact le_of_eq (by field_simp;ring)
  have g := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le m
    (show (-1/2:ℝ)-σ ≤ -1/2+0 by linarith)) bp.le
  have tight (x y) := (f.entry_cap pp l t x y).trans (common (by linarith))
  refine ⟨?_,fun x y => (tight x y).trans g,
    fun i j => ((f.pair_cap pp l i j).trans (common (by linarith))).trans g,
    fun b x y => (f.local_cap pp l t b x y).trans (common (by linarith)),?_,tight⟩
  · intro z
    refine (f.columns pp l z).trans ?_
    rw [show 8*nV V*(1/(δ*n/4)) = 32*(nV V/n)/δ by field_simp;ring]
    exact div_le_div_of_nonneg_right (by nlinarith [(div_le_one np).mpr mn]) p.le
  intro b x z w
  refine (f.edge_cap pp l b x z w).trans ?_
  rw [show 2*(1/(δ*n/4)) = (8/δ)/n by field_simp;ring]
  exact (div_le_div_of_nonneg_left (by positivity) mp mn).trans
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) p.le) mp.le)

theorem rank {δ n : ℝ} (p : 0 < δ) (m : 0 < nV V) (mn : nV V ≤ n)
    (l : f.minimum (δ*n/4)) {R : ℕ} (r : 1 ≤ R) (t : f.bounded R)
    (W : Submodule ℝ (V → ℝ)) (w : f.sys.compatible W) :
    (Module.finrank ℝ W : ℝ) ≤ (96/δ)*(R:ℝ) := by
  have np := m.trans_le mn
  have pp : 0 < δ*n/4 := by positivity
  refine (f.sys.rank_lossless W w (f.no_loss pp l) (by positivity) (f.entry_cap pp l t)).trans ?_
  have rp : (1:ℝ) ≤ R := by exact_mod_cast r
  have z := mul_le_mul_of_nonneg_left mn (show (0:ℝ) ≤ 16/3 by norm_num)
  refine (mul_le_mul_of_nonneg_right z (by positivity)).trans ?_
  field_simp
  linarith
end Frame
end Selected

end
end Green27.Repair
#print axioms Green27.Repair.Selected.Frame.no_loss
#print axioms Green27.Repair.Selected.Frame.event
#print axioms Green27.Repair.Selected.Frame.total
#print axioms Green27.Repair.Selected.Frame.graph_cap
#print axioms Green27.Repair.Selected.Frame.columns
#print axioms Green27.Repair.Selected.Frame.pair_cap
#print axioms Green27.Repair.Selected.Frame.edge_cap
#print axioms Green27.Repair.Selected.Frame.local_cap
#print axioms Green27.Repair.Selected.Frame.entry_cap
#print axioms Green27.Repair.Selected.Frame.spread
#print axioms Green27.Repair.Selected.Frame.rank
