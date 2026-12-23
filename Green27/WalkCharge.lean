import Green27.WalkLocal

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def swapHit (z : ZMod p) (e : ZMod p × ZMod p) : Prop :=
  ∃ b ∈ w.graph z, e.2=w.tail b ∧ w.tail e=b.2

def both (z x : ZMod p) :=
  w.echo z x + w.draw x (fun j => if w.swapHit z (x,j) then 1 else 0)

theorem both_pos (z x : ZMod p) : 0 ≤ w.both z x :=
  add_nonneg (w.echo_pos _ _) (w.draw_pos (fun _ _ => by split <;> norm_num))

theorem both_cap (z x : ZMod p) : w.both z x ≤ 2 := by
  refine (add_le_add (w.echo_le _ _) (w.draw_le (c:=1) (by norm_num) ?_)).trans (by norm_num)
  intro _ _; split <;> norm_num

theorem both_rare (s : Scale A.card) (z x : ZMod p) :
    w.move (w.move (w.move (w.both z))) x ≤ tiny A.card := by
  apply (w.move_smooth s (w.both_pos z) x).trans
  have k : ((w.rows.filter (w.swapHit z)).card:ℝ) ≤ 9*w.massN*(A.card:ℝ)^entryExp := by
    refine (w.pair_sum (H:=w.swapHit z) s (w.graph z) w.tail Prod.snd (fun _ _ h => h)).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast w.graph_size z)
      (Real.rpow_nonneg s.pos.le _)
  have e : ∑ y, w.both z y ≤ 18*(A.card:ℝ)^entryExp := by
    unfold both echo
    rw [sum_add_distrib,w.row_sum (fun e => if w.mimic z e then 1 else 0),
      w.row_sum (fun e => if w.swapHit z e then 1 else 0),← add_div,
      ← sum_filter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
      mul_one,mul_one,div_le_iff₀ (by exact_mod_cast w.size_pos)]
    linarith only [w.mimic_count s z,k]
  refine (mul_le_mul_of_nonneg_left e (Real.rpow_nonneg s.pos.le _)).trans ?_
  have c := (s.const (by norm_num : (0:ℝ) ≤ 18) (by norm_num)).prod (s.npow entryExp) s
  exact (((s.npow (-0.5000000005)).prod c s).up s (b:=stepExp)
    (by norm_num [entryExp,gap,stepExp])).2

def charge (S : Finset (ZMod p)) (z y x j : ZMod p) : Prop :=
  (¬Disjoint (w.ends (x,j)) (w.near z y)) ∨
  (¬Disjoint (w.ends (x,j)) (w.nearSet z S)) ∨
  w.mimic z (x,j) ∨ w.swapHit z (x,j)

theorem charge_cost (s : Scale A.card) (z y x : ZMod p) {S : Finset (ZMod p)}
    (c : Cost A.card S.card thinExp) :
    w.draw x (fun j => if w.charge S z y x j then 1 else 0) ≤
      2*tiny A.card + w.both z x := by
  rw [two_mul]
  refine le_trans ?_ (add_le_add (add_le_add (w.hit_one s x z y) (w.hit_near s x z c)) le_rfl)
  unfold both echo
  simp only [← draw_add]
  apply w.draw_mono
  intro j _
  unfold charge
  split_ifs <;> norm_num <;> tauto

end Tab.Residual
end
#print axioms Tab.Residual.both_rare
#print axioms Tab.Residual.charge_cost

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
theorem unchanged {S : Finset (ZMod p)} {z y x j : ZMod p}
    (h : ¬w.charge S z y x j) :
    w.span z (S ∪ w.ends (x,j)) ≤ w.span z S := by
  unfold span
  apply card_le_card
  intro e he
  obtain ⟨g,a,b⟩ := mem_filter.mp he
  have ne : e.2 ≠ w.tail e := (w.distinct (w.graph_mem g)).2.1
  have left : e.2 ∈ w.ends e := mem_insert_self _ _
  have right : w.tail e ∈ w.ends e := mem_insert_of_mem (mem_singleton_self _)
  refine mem_filter.mpr ⟨g,?_⟩
  rcases mem_union.mp a with a|a <;> rcases mem_union.mp b with b|b
  · exact ⟨a,b⟩
  · exact (h (Or.inr (Or.inl (not_disjoint_iff.mpr
      ⟨_,b,mem_biUnion.mpr ⟨_,a,w.neighbor g left right⟩⟩)))).elim
  · exact (h (Or.inr (Or.inl (not_disjoint_iff.mpr
      ⟨_,a,mem_biUnion.mpr ⟨_,b,w.neighbor g right left⟩⟩)))).elim
  · change e.2 ∈ ({j,w.leaf x j} : Finset (ZMod p)) at a
    change w.tail e ∈ ({j,w.leaf x j} : Finset (ZMod p)) at b
    rw [mem_insert,mem_singleton] at a b
    exfalso
    apply h
    right; right
    rcases a with a|a <;> rcases b with b|b
    · exact (ne (a.trans b.symm)).elim
    · exact Or.inl ⟨e,g,a.symm,b.symm⟩
    · exact Or.inr ⟨e,g,b.symm,a.symm⟩
    exact (ne (a.trans b.symm)).elim

theorem span_step (z y : ZMod p) (S : Finset (ZMod p)) :
    w.span z (insert y S) ≤ w.span z S + (S ∩ w.near z y).card * 18 := by
  let f := fun t => ((w.graph z).filter fun e => e.2=y ∧ w.tail e=t) ∪
                    ((w.graph z).filter fun e => e.2=t ∧ w.tail e=y)
  have b (t) : (f t).card ≤ 18 :=
    (card_union_le _ _).trans (Nat.add_le_add (w.graph_pair _ _ _) (w.graph_pair _ _ _))
  let U := S ∩ w.near z y
  let O := (w.graph z).filter fun e => e.2 ∈ S ∧ w.tail e ∈ S
  unfold span
  refine le_trans (card_le_card (t:=O ∪ U.biUnion f) ?_)
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le_card_mul U f _
      (fun t _ => b t)) _))
  intro e he
  obtain ⟨g,a,c⟩ := mem_filter.mp he
  have ne : e.2 ≠ w.tail e := (w.distinct (w.graph_mem g)).2.1
  have left : e.2 ∈ w.ends e := mem_insert_self _ _
  have right : w.tail e ∈ w.ends e := mem_insert_of_mem (mem_singleton_self _)
  rcases mem_insert.mp a with rfl|aa <;> rcases mem_insert.mp c with k|cc
  · exact (ne k.symm).elim
  · exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_inter.mpr
      ⟨cc,w.neighbor g left right⟩,mem_union_left _ (mem_filter.mpr ⟨g,rfl,rfl⟩)⟩)
  · subst y
    exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_inter.mpr
      ⟨aa,w.neighbor g right left⟩,mem_union_right _ (mem_filter.mpr ⟨g,rfl,rfl⟩)⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨g,aa,cc⟩)

end Tab.Residual
end
#print axioms Tab.Residual.unchanged
#print axioms Tab.Residual.span_step

end Green27.Sparse
