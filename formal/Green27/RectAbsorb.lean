import Green27.RectSample

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Blocks
variable {X : Type} [DecidableEq X]
def reach (R : X → X → Prop) (x y : X) := R x y ∨ ∃ z, R x z ∧ R z y

/-- T is the set of touched nonroots. Everything outside T is retained. -/
theorem absorption (P T : Finset X) (sub : T ⊆ P) (R : X → X → Prop)
    (sym : ∀ x y, R x y → R y x)
    (active : ∀ x ∈ T, ∃ y ∈ P, x≠y ∧ R x y) :
    ∃ L ⊆ T, T.card ≤ 2*L.card ∧ ∀ x ∈ L, ∃ y ∈ P \ L, reach R x y := by
  let B (x) := insert x (P.filter (R x))
  let good := fun S : Finset X => (∀ x ∈ S, B x ⊆ T) ∧ (S : Set X).PairwiseDisjoint B
  let all := T.powerset.filter good
  have empty : ∅ ∈ all := by simp [all,good]
  obtain ⟨S,h,m⟩ := all.exists_max_image Finset.card ⟨_,empty⟩
  obtain ⟨s,b,d⟩ := mem_filter.mp h
  have ss := mem_powerset.mp s
  have ub : 2*S.card ≤ T.card := by
    have v : S.biUnion B ⊆ T := by
      intro x hx
      obtain ⟨i,k,l⟩ := mem_biUnion.mp hx
      exact b _ k l
    have le := card_le_card v
    rw [card_biUnion d] at le
    have u (x) (hx : x ∈ S) : 2 ≤ (B x).card := by
      obtain ⟨y,k,n,a⟩ := active x (ss hx)
      exact one_lt_card.mpr ⟨x,mem_insert_self _ _,y,mem_insert_of_mem (mem_filter.mpr ⟨k,a⟩),n⟩
    simpa only [sum_const,smul_eq_mul,mul_comm] using (sum_le_sum u).trans le
  refine ⟨T \ S,sdiff_subset,by have := card_sdiff_add_card_eq_card ss;omega,?_⟩
  intro x hx
  obtain ⟨xt,n⟩ := mem_sdiff.mp hx
  by_cases k : B x ⊆ T
  · have e : ∃ y ∈ S, ¬ Disjoint (B x) (B y) := by
      by_contra! v
      have g : insert x S ∈ all := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset xt ss),?_,?_⟩
        · exact fun y hy => (mem_insert.mp hy).elim (by rintro rfl;exact k) (b y)
        intro i hi j hj ne
        rcases mem_insert.mp hi with rfl|a <;> rcases mem_insert.mp hj with rfl|z
        · exact (ne rfl).elim
        · exact v _ z
        · exact (v _ a).symm
        exact d a z ne
      have := m _ g
      rw [card_insert_of_notMem n] at this;omega
    obtain ⟨y,hy,link⟩ := e
    obtain ⟨z,l,r⟩ := not_disjoint_iff.mp link
    refine ⟨y,mem_sdiff.mpr ⟨sub (ss hy),fun t => (mem_sdiff.mp t).2 hy⟩,?_⟩
    rcases mem_insert.mp l with rfl|a <;> rcases mem_insert.mp r with rfl|w
    · contradiction
    · exact Or.inl (sym _ _ (mem_filter.mp w).2)
    · exact Or.inl (mem_filter.mp a).2
    exact Or.inr ⟨z,(mem_filter.mp a).2,sym _ _ (mem_filter.mp w).2⟩
  obtain ⟨y,hy,t⟩ := not_subset.mp k
  have z := mem_filter.mp ((mem_insert.mp hy).resolve_left (fun e => t (e.symm ▸ xt)))
  exact ⟨y,mem_sdiff.mpr ⟨z.1,fun a => t (mem_sdiff.mp a).1⟩,Or.inl z.2⟩
end Blocks
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Blocks.absorption

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Blocks
variable {X : Type} [AddCommGroup X] [DecidableEq X]
def shifted (F M : Finset X) (e : X) :=
  e ∈ F ∨ ∃ z ∈ F, ∃ a ∈ M, ∃ b ∈ M, e=a-b+z
def edge (F M : Finset X) (x y : X) :=
  x ≠ y ∧ (shifted F M (x-y) ∨ shifted F M (y-x))
def touch (S P F M : Finset X) :=
  S.filter fun x => ∃ y ∈ P, edge F M x y
def eligible (P F : Finset X) (x y : X) :=
  x≠y ∧ ∃ u ∈ P, ∃ v ∈ P, ∃ e ∈ F, x+y=u+v+e ∧
    ¬ ((x=u ∧ y=v) ∨ (x=v ∧ y=u))

theorem row_choice {S P F : Finset X} (sub : S ⊆ P) {x y : X}
    (a : x ∈ S) (b : y ∈ S) (h : eligible P F x y) :
    ∃ u ∈ P, ∀ M : Finset X, u ∈ M →
      (x ∈ M → y ∈ touch S P F M) ∧ (y ∈ M → x ∈ touch S P F M) := by
  obtain ⟨n,u,hu,v,hv,e,t,k⟩ := h
  have good (i j : X) (oi : i ∈ P) (oj : j ∈ P) (z : x+y=i+j+e)
      (nx : x ≠ j) (ny : y ≠ j) :
      ∃ u ∈ P, ∀ M : Finset X, u ∈ M →
        (x ∈ M → y ∈ touch S P F M) ∧ (y ∈ M → x ∈ touch S P F M) := by
    refine ⟨i,oi,fun M m => ⟨fun l => mem_filter.mpr ⟨b,j,oj,ny,.inl (.inr ?_)⟩,
      fun l => mem_filter.mpr ⟨a,j,oj,nx,.inl (.inr ?_)⟩⟩⟩
    · exact ⟨e,t,i,m,x,l,by linear_combination (norm:=abel) z⟩
    exact ⟨e,t,i,m,y,l,by linear_combination (norm:=abel) z⟩
  by_cases c : x≠v ∧ y≠v
  · exact good u v hu hv k.1 c.1 c.2
  by_cases d : x≠u ∧ y≠u
  · exact good v u hv hu (by rw [add_comm v];exact k.1) d.1 d.2
  have q : x-y=e ∨ y-x=e := by
    obtain ⟨r,m⟩ := k
    have g : (u=x ∧ v=x) ∨ (u=y ∧ v=y) := by grind
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · right;linear_combination (norm:=abel) r
    left;linear_combination (norm:=abel) r
  have r (M : Finset X) : shifted F M (x-y) ∨ shifted F M (y-x) :=
    by
      rcases q with h|h
      · exact Or.inl (Or.inl (by rw [h];exact t))
      exact Or.inr (Or.inl (by rw [h];exact t))
  exact ⟨x,sub a,fun M _ => ⟨fun _ => mem_filter.mpr ⟨b,x,sub a,n.symm,(r M).symm⟩,
    fun _ => mem_filter.mpr ⟨a,y,sub b,n,r M⟩⟩⟩
end Blocks
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Blocks.row_choice

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Blocks
variable {X : Type} [AddCommGroup X] [DecidableEq X]
def partners (S P F : Finset X) (x : X) := S.filter (eligible P F x)

theorem many {S P F : Finset X} {c : ℝ} (sn : S.Nonempty)
    (h : c*(S.card:ℝ)^2 ≤ ∑ x ∈ S, ((partners S P F x).card:ℝ)) :
    c/2*S.card ≤ ((S.filter fun x => c/2*S.card ≤ ((partners S P F x).card:ℝ)).card:ℝ) := by
  let U := S.filter fun x => c/2*S.card ≤ ((partners S P F x).card:ℝ)
  have q := sum_sdiff (f:=fun x => ((partners S P F x).card:ℝ)) (show U ⊆ S from filter_subset _ _)
  have b := sum_le_card_nsmul U (fun x => ((partners S P F x).card:ℝ)) (S.card:ℝ)
    (fun _ _ => Nat.cast_le.mpr (card_filter_le _ _))
  have p : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr sn
  have a : 0 ≤ c/2*S.card ∨ c/2*S.card < 0 := le_or_gt _ _
  rcases a with a|a
  · have d := sum_le_card_nsmul (S \ U) (fun x => ((partners S P F x).card:ℝ)) (c/2*S.card)
      (fun i hi => le_of_not_ge (fun m => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,m⟩)))
    rw [nsmul_eq_mul] at b d
    have l := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (show (S \ U).card ≤ S.card from card_le_card sdiff_subset)) a
    apply le_of_mul_le_mul_right _ p
    change c/2*S.card*S.card ≤ U.card*(S.card:ℝ)
    linarith only [h,q,b,d,l]
  exact a.le.trans (Nat.cast_nonneg _)

theorem contraction (S P F : Finset X) (sub : S ⊆ P) (sn : S.Nonempty)
    (c : ℝ) (cp : 0 < c)
    (dense : c*(S.card:ℝ)^2 ≤ ∑ x ∈ S, ((partners S P F x).card:ℝ)) :
    ∃ M ⊆ P, (M.card:ℝ) ≤ 4*P.card/Real.sqrt S.card ∧ ∃ L ⊆ S,
      min (c/8) (c^2/32)*S.card ≤ (L.card:ℝ) ∧
      ∀ x ∈ L, ∃ y ∈ P \ L, reach (edge F M) x y := by
  let U := S.filter fun x => c/2*S.card ≤ ((partners S P F x).card:ℝ)
  have choice (i) (a : i ∈ U) (j) (b : j ∈ partners S P F i) :=
    row_choice sub (mem_filter.mp a).1 (mem_filter.mp b).1 (mem_filter.mp b).2
  choose! f v k using choice
  have p : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr sn
  have t : (S.card:ℝ) ≤ P.card := Nat.cast_le.mpr (card_le_card sub)
  have l : 1 ≤ Real.sqrt S.card := Real.one_le_sqrt.mpr (by exact_mod_cast card_pos.mpr sn)
  have goals (M : Finset X) (a : M ⊆ P) (b : (M.card:ℝ) ≤ 4*P.card/Real.sqrt S.card)
      (g : 2*(min (c/8) (c^2/32)*S.card) ≤ ((touch S P F M).card:ℝ)) :
      ∃ M ⊆ P, (M.card:ℝ) ≤ 4*P.card/Real.sqrt S.card ∧ ∃ L ⊆ S,
      min (c/8) (c^2/32)*S.card ≤ (L.card:ℝ) ∧
      ∀ x ∈ L, ∃ y ∈ P \ L, reach (edge F M) x y := by
    obtain ⟨L,sl,size,r⟩ := absorption P (touch S P F M)
      ((filter_subset _ _).trans sub) (edge F M) (fun _ _ e => ⟨e.1.symm,e.2.symm⟩)
      (by intro i hi;obtain ⟨j,hj,u⟩ := (mem_filter.mp hi).2; exact ⟨j,hj,u.1,u⟩)
    refine ⟨M,a,b,L,sl.trans (filter_subset _ _),?_,r⟩
    have d : ((touch S P F M).card:ℝ) ≤ 2*L.card := by exact_mod_cast size
    linarith
  rcases Sampling.two_sided U S P (partners S P F) f (c/2) (c/2)
    (by positivity) (by positivity) sn (many sn dense)
    (fun _ _ => filter_subset _ _) (fun _ h => (mem_filter.mp h).2) v with
    ⟨i,hi,W,w,u,h⟩|⟨T,a,W,b,z,h⟩
  · refine goals (insert i W) (insert_subset (sub (mem_filter.mp hi).1) w) ?_ ?_
    · have b : ((insert i W).card:ℝ) ≤ W.card+1 := by exact_mod_cast card_insert_le i W
      rw [le_div_iff₀ (by positivity)]
      nlinarith [Real.sq_sqrt p.le]
    have e : (partners S P F i).filter (fun j => f i j ∈ W) ⊆ touch S P F (insert i W) := by
      intro j hj
      obtain ⟨m,n⟩ := mem_filter.mp hj
      exact (k i hi j m _ (mem_insert_of_mem n)).1 (mem_insert_self _ _)
    linarith only [h,(Nat.cast_le (α:=ℝ)).mpr (card_le_card e),
      mul_le_mul_of_nonneg_right (min_le_left (c/8) (c^2/32)) p.le]
  refine goals (T ∪ W) (union_subset (a.trans sub) b) ?_ ?_
  · have l : ((T ∪ W).card:ℝ) ≤ (T.card:ℝ)+W.card := by exact_mod_cast card_union_le T W
    exact (l.trans z).trans (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  have e : Sampling.served U (Sampling.marks (partners S P F) f T) W ⊆ touch S P F (T ∪ W) := by
    intro i hi
    obtain ⟨m,n⟩ := mem_filter.mp hi
    obtain ⟨u,hu,hw⟩ := not_disjoint_iff.mp n
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    obtain ⟨r,s⟩ := mem_inter.mp hj
    exact (k i m j r _ (mem_union_right T hw)).2 (mem_union_left _ s)
  linarith only [h,(Nat.cast_le (α:=ℝ)).mpr (card_le_card e),
    mul_le_mul_of_nonneg_right (min_le_right (c/8) (c^2/32)) p.le]
end Blocks
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Blocks.contraction
