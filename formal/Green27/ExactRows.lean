import Green27.ExactEstimates

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Exact
open Green27.Sparse.Field
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Strict.Residual A)
def labels := w.rows.filter fun e => e.1.val < e.2.val
theorem kept (e : labels w) : e.val ∈ w.rows := (mem_filter.mp e.property).1
theorem ordered (e : labels w) : e.val.1.val < e.val.2.val := (mem_filter.mp e.property).2
def rows : Rows w.T.D (labels w) where
  l e := ⟨_,(w.labels (kept w e)).1⟩
  r e := ⟨_,(w.labels (kept w e)).2.1⟩
  u e := ⟨_,(w.labels (kept w e)).2.2.1⟩
  v e := ⟨_,(w.labels (kept w e)).2.2.2⟩
  heavy _ i z := w.hot i.val z.val
  four := by
    intro e
    let i := e.val.1
    let j := e.val.2
    have h : (i,j) ∈ w.rows := kept _ e
    have k := w.oriented i j
    have r := Table.pool_rev h
    obtain ⟨a,b,c⟩ := w.distinct h
    exact ⟨fun t => (Table.members h).2.2.1 (congrArg Subtype.val t),
      fun t => Table.all_distinct w.valid w.keep r k.rev.flip (congrArg Subtype.val t),
      fun t => Table.all_distinct w.valid w.keep r k.rev (congrArg Subtype.val t),
      fun t => a (congrArg Subtype.val t),fun t => b (congrArg Subtype.val t),
      fun t => c (congrArg Subtype.val t)⟩
  unique := by
    intro e j t
    rcases t with ⟨a,b⟩|⟨a,b⟩
    · exact Subtype.ext (Prod.ext (congrArg Subtype.val a) (congrArg Subtype.val b))
    have x : e.val.1=j.val.2 := congrArg Subtype.val a
    have y : e.val.2=j.val.1 := congrArg Subtype.val b
    have z := ordered w e
    rw [x,y] at z
    exact (lt_asymm z (ordered w j)).elim
  matching := fun e _ => w.off (kept w e)

theorem output (x z : w.T.D) : number ((rows w).output x z) ≤ 8 := by
  rw [card_count]
  have m := w.T.out_cap x.val z.val
  norm_cast
  refine le_trans ?_ m
  apply card_le_card_of_injOn Subtype.val _ (fun _ _ _ _ h => Subtype.ext h)
  intro e he
  obtain ⟨a,b,n⟩ := (mem_filter.mp he).2
  have r := w.oriented e.val.1 e.val.2
  have k := w.labels (kept w e)
  refine mem_filter.mpr ⟨mem_product.mpr ⟨k.1,k.2.1⟩,?_⟩
  rcases a with rfl|rfl <;> rcases b with rfl|rfl
  · exact (n rfl).elim
  · exact r
  · exact r.flip
  exact (n rfl).elim

def other (x : w.T.D) (e : labels w) := ((rows w).partner x e).val

theorem source {x : w.T.D} {e : labels w} (a : (rows w).src e x) :
    (x.val,other w x e) ∈ w.rows ∧ w.T.row x.val (other w x e) ((rows w).u e).val ((rows w).v e).val := by
  have n := ((rows w).four e).1
  have q := w.oriented e.val.1 e.val.2
  rcases a with rfl|rfl
  · simp only [other,Rows.partner,if_pos rfl]
    exact ⟨kept w e,q⟩
  simp only [other,Rows.partner,if_neg n.symm]
  exact ⟨Table.pool_rev (kept w e),q.rev⟩

theorem cross_bound (x z : w.T.D) :
    number ((rows w).cross x z) ≤
      ((w.T.linkSet w.I (Strict.light A.card) x.val z.val).card:ℝ) := by
  rw [card_count,Nat.cast_le]
  apply card_le_card_of_injOn (other w x)
  · intro e he
    obtain ⟨a,b⟩ := (mem_filter.mp he).2
    obtain ⟨m,r⟩ := source w a
    refine mem_filter.mpr ⟨(w.labels m).2.1,m,?_⟩
    rcases b with rfl|rfl
    · exact r.mem
    exact r.flip.mem
  intro e he j hj h
  have a := (mem_filter.mp he).2.1
  have b := (mem_filter.mp hj).2.1
  have u : (rows w).partner x e = (rows w).partner x j := Subtype.ext h
  apply (rows w).unique
  have k := ((rows w).four e).1
  have v := ((rows w).four j).1
  unfold Rows.partner at u
  unfold Rows.src at a b
  grind
end Exact
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Exact.output
#print axioms Green27.Repair.Rectangle.Exact.cross_bound

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Exact
open Green27.Sparse.Field
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Strict.Residual A)
theorem cross_col (x z : w.T.D) :
    number ((rows w).cross x z) ≤ ((w.T.col w.I x.val z.val).card:ℝ) := by
  refine (cross_bound w x z).trans (Nat.cast_le.mpr (card_le_card ?_))
  intro j hj
  obtain ⟨_,k,t⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨(Table.members k).2.1,t⟩

theorem cross_size (s : Scale A.card) (x z : w.T.D) :
    number ((rows w).cross x z) ≤ (A.card:ℝ)^Strict.entryExp := by
  by_cases k : x.val ∈ w.I
  · exact (cross_col w _ _).trans (w.entry s k _).2
  have a : w.T.linkSet w.I (Strict.light A.card) x.val z.val=∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ h => k (Table.members (mem_filter.mp h).2.1).1
  refine (cross_bound w x z).trans ?_
  rw [a,card_empty,Nat.cast_zero];positivity

theorem rare (s : Scale A.card) (x z : w.T.D) :
    number ((rows w).light x z) ≤ (A.card:ℝ)^(0.49999989+gap) := by
  by_cases q : w.hot x.val z.val
  · have a : univ.filter ((rows w).light x z) = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun _ h => (mem_filter.mp h).2.2 q)
    rw [card_count,a,card_empty,Nat.cast_zero]
    positivity
  refine (count_mono (fun _ h => h.1 : ∀ e, (rows w).light x z e →
    (rows w).cross x z e)).trans ((cross_col w x z).trans ?_)
  exact (Nat.cast_le.mpr (le_of_not_ge q)).trans (Strict.lowL s).2

theorem rect (s : Scale A.card) (Y W : Finset w.T.D)
    (hy : (Y.card:ℝ) ≤ nV w.T.D ^ cutExp) (hw : (W.card:ℝ) ≤ nV w.T.D ^ cutExp) :
    (rows w).records Y W ≤ (A.card:ℝ)^Strict.rectExp := by
  have b : nV w.T.D ≤ A.card := by rw [nV,Fintype.card_coe];exact_mod_cast (w.bounds s).2
  have t (X : Finset w.T.D) (x : (X.card:ℝ) ≤ nV w.T.D ^ cutExp) :
      Cost A.card (X.image Subtype.val).card cutExp :=
    ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr card_image_le).trans (x.trans
      (Real.rpow_le_rpow (Nat.cast_nonneg _) b (by norm_num [cutExp])))⟩
  have h := (w.rectangle s _ _ (t Y hy) (t W hw)).2
  simp only [sum_image (Subtype.val_injective.injOn),Nat.cast_sum] at h
  exact le_trans (sum_le_sum (s:=Y) fun x _ => sum_le_sum (s:=W)
    fun z _ => cross_bound w x z) h

theorem represented {x z : ZMod p} (h : (x,z) ∈ w.rows) :
    ∃ e : labels w, (e.val.1=x ∧ e.val.2=z) ∨ (e.val.1=z ∧ e.val.2=x) := by
  have n := (ZMod.val_injective p).ne (Table.members h).2.2.1
  rcases lt_or_gt_of_ne n with e|e
  · exact ⟨⟨(x,z),mem_filter.mpr ⟨h,e⟩⟩,.inl ⟨rfl,rfl⟩⟩
  exact ⟨⟨(z,x),mem_filter.mpr ⟨Table.pool_rev h,e⟩⟩,.inr ⟨rfl,rfl⟩⟩

theorem missing : (rows w).missing ≤ (w.misses:ℝ) := by
  let U := w.T.D
  let F (x : ZMod p) := w.rows.filter fun b => b.1=x
  have t (x : U) : (↑(F x.val).card:ℝ) ≤ number (fun e => (rows w).src e x) := by
    rw [card_count,Nat.cast_le]
    let J := univ.filter fun e => (rows w).src e x
    have b : F x.val ⊆ J.image (fun j => (x.val,other w x j)) := by
      rintro ⟨a,z⟩ m
      obtain ⟨h,e⟩ := mem_filter.mp m
      change a=x.val at e
      subst a
      obtain ⟨j,q⟩ := represented w h
      have r : (rows w).l j ≠ (rows w).r j := ((rows w).four j).1
      rcases q with ⟨l,y⟩|⟨l,y⟩
      · have g : x=(rows w).l j := Subtype.ext l.symm
        exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,Or.inl g⟩,
          Prod.ext rfl (by simp only [other,Rows.partner,if_pos g];exact y)⟩
      have g : x=(rows w).r j := Subtype.ext y.symm
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,Or.inr g⟩,
        Prod.ext rfl (by simp only [other,Rows.partner,if_neg (show x≠(rows w).l j by exact g ▸ r.symm)];exact l)⟩
    exact (card_le_card b).trans card_image_le
  have f : ∑ x : U, (F x.val).card = w.rows.card := by
    rw [← sum_subtype U (fun _ => Iff.rfl) (fun x => (F x).card)]
    unfold F
    rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr (fun b hb => (w.labels hb).1)]
  have sub : w.rows ⊆ U ×ˢ U := fun _ h =>
    mem_product.mpr ⟨(w.labels h).1,(w.labels h).2.1⟩
  have c := card_sdiff_add_card_eq_card sub
  rw [card_product] at c
  have g : (w.misses:ℝ)+w.rows.card = U.card*(U.card:ℝ) := by exact_mod_cast c
  have k := sum_le_sum (s:=univ) fun j _ => t j
  rw [← Nat.cast_sum,f] at k
  rw [Rows.missing,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,nV,Fintype.card_coe]
  exact sub_le_iff_le_add.mpr (g.ge.trans (add_le_add le_rfl k))
end Exact
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Exact.rect
#print axioms Green27.Repair.Rectangle.Exact.missing

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Exact
open Green27.Sparse.Field
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Strict.Residual A)
theorem output_two (x z : w.T.D) : number ((rows w).output x z) ≤ 2 := by
  let S := univ.filter ((rows w).output x z)
  let y := canon (x.val,z.val)
  let T := (w.T.D ×ˢ w.T.D).filter fun a => w.T.f a.1 a.2 = (y.1,y.2)
  have capacity : T.card ≤ 4 := w.T.capacity _ _
  have mem (e) (h : e ∈ S) : e.val ∈ T ∧ e.val.swap ∈ T := by
    have q := w.labels (kept w e)
    have k : w.T.row e.val.1 e.val.2 x.val z.val := by
      obtain ⟨a,b,n⟩ := (mem_filter.mp h).2
      have v := w.oriented e.val.1 e.val.2
      rcases a with rfl|rfl <;> rcases b with rfl|rfl
      · exact (n rfl).elim
      · exact v
      · exact v.flip
      exact (n rfl).elim
    have p : w.T.f e.val.1 e.val.2 = y := by
      rw [← w.sorted _ q.1 _ q.2.1]
      rcases k with k|k
      · rw [k]
      rw [k];exact canon_swap _ _
    exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨q.1,q.2.1⟩,p⟩,
      mem_filter.mpr ⟨mem_product.mpr ⟨q.2.1,q.1⟩,(w.T.sym _ _).trans p⟩⟩
  let f (e : labels w) := e.val.swap
  have inj : Function.Injective f := fun _ _ a => Subtype.ext (Prod.swap_injective a)
  have dis : Disjoint (S.image Subtype.val) (S.image f) := by
    rw [disjoint_left]
    intro a h k
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    obtain ⟨j,_,e⟩ := mem_image.mp k
    have m := ordered w i
    rw [← e] at m
    exact lt_asymm (ordered w j) m
  have sub : S.image Subtype.val ∪ S.image f ⊆ T := by
    intro a h
    rcases mem_union.mp h with l|l <;> obtain ⟨e,he,rfl⟩ := mem_image.mp l
    · exact (mem e he).1
    exact (mem e he).2
  have c := (card_le_card sub).trans capacity
  rw [card_union_of_disjoint dis,card_image_of_injective _ Subtype.val_injective,
    card_image_of_injective _ inj] at c
  rw [card_count]
  exact_mod_cast (by omega : S.card ≤ 2)
end Exact
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Exact.output_two
