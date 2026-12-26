import Green27.RectRecovery

namespace Green27.Sparse.Tab.Strict
open Finset
open scoped Classical
noncomputable section
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
theorem prepare [Fintype G] {A D M : Finset G} {r : ℕ} {p : Frame G}
    (nus : NoUniqueSums A) (st : Stage p A M D r) (ord : p.Orders M r) :
    ∃ T : Table G, T.D = D ∧ (∀ i ∈ D, ∀ j ∈ D, canon (T.f i j) = T.f i j) ∧ Accurate T p M (8*r) := by
  classical
  obtain ⟨f₀,h₀⟩ := stage_rows nus st ord
  let f := fun e => canon (f₀ e)
  have good : rawPair D f p M r := by
    intro i hi j hj
    obtain ⟨a,b,c⟩ := h₀ i hi j hj
    unfold f
    rcases canon_cases (f₀ (i,j)) with e|e
    · rw [e];exact ⟨a,b,c⟩
    rw [e]
    exact ⟨mem_product.mpr (mem_product.mp a).symm,
      fun z => b (samePair_trans z (Or.inr ⟨rfl,rfl⟩)),by
        simp only [Prod.fst_swap,Prod.snd_swap];rw [add_comm (f₀ (i,j)).2];exact c⟩
  let I := (D ×ˢ D).image canon
  obtain ⟨c,keep,inj,fixed⟩ := cycle_map I f
  let g := fun x => if c x = x then f x else c x
  have bound (s) (hs : s ∈ I) :
      g s ∈ D ×ˢ D ∧ ¬SamePair s.1 s.2 (g s).1 (g s).2 ∧
      p.Cheap M (8*r) (s.1+s.2-((g s).1+(g s).2)) := by
    obtain ⟨mem,eq⟩ := canon_ok s hs
    obtain ⟨ho,hd,err⟩ := good s.1 (mem_product.mp mem).1 s.2 (mem_product.mp mem).2
    by_cases h : c s = s
    · rw [show g s=f s by simp [g,h]]
      exact ⟨ho,hd,err.incl Subset.rfl (by omega)⟩
    rw [show g s=c s by simp [g,h]]
    obtain ⟨child,same⟩ := keep s hs
    obtain ⟨inD,eq'⟩ := canon_ok (c s) child
    have err' := (good _ (mem_product.mp inD).1 _ (mem_product.mp inD).2).2.2
    change p.Cheap M (4*r) ((c s).1+(c s).2-((f (c s)).1+(f (c s)).2)) at err'
    change p.Cheap M (4*r) (s.1+s.2-((f s).1+(f s).2)) at err
    rw [same] at err'
    refine ⟨inD,fun he => h (eq'.symm.trans ((canon_same (s:=s) (t:=c s) he).symm.trans eq)),?_⟩
    have delta := err.sub err'
    rw [sub_sub_sub_cancel_right] at delta
    exact delta.incl Subset.rfl (by omega)
  have few (x : G × G) : (I.filter (fun t => g t = x)).card ≤ 2 := by
    let P := I.filter (fun y => c y = y ∧ f y=x)
    let Q := I.filter (fun y => c y = x)
    have le₁ : P.card ≤ 1 := by
      rw [card_le_one]
      intro i hi j hj
      obtain ⟨a,b,d⟩ := mem_filter.mp hi
      obtain ⟨e,_,h⟩ := mem_filter.mp hj
      exact (fixed i a b j e (h.trans d.symm)).symm
    have le₂ : Q.card ≤ 1 := by
      rw [card_le_one]
      intro i hi j hj
      obtain ⟨a,b⟩ := mem_filter.mp hi
      obtain ⟨d,e⟩ := mem_filter.mp hj
      exact inj a d (b.trans e.symm)
    have sub : I.filter (fun t => g t = x) ⊆ P ∪ Q := by
      intro t ht
      obtain ⟨a,b⟩ := mem_filter.mp ht
      unfold g at b
      split at b
      · exact mem_union_left _ (mem_filter.mpr ⟨a,by assumption,b⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨a,b⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (by omega))
  let F := fun x y => g (canon (x,y))
  have mem (x) (hx : x ∈ D) (y) (hy : y ∈ D) : canon (x,y) ∈ I :=
    mem_image_of_mem _ (mem_product.mpr ⟨hx,hy⟩)
  have ne (x) (hx : x ∈ D) (y) (hy : y ∈ D) : ¬SamePair x y (F x y).1 (F x y).2 := by
    intro h
    apply (bound _ (mem x hx y hy)).2.1
    apply samePair_trans _ h
    rcases canon_cases (x,y) with c|c <;> rw [c]
    · exact samePair_refl _ _
    · exact Or.inr ⟨rfl,rfl⟩
  have capacity (u v : G) :
      ((D ×ˢ D).filter (fun t => F t.1 t.2=(u,v))).card ≤ 4 := by
    let Y := I.filter (fun t => g t=(u,v))
    let Z := (D ×ˢ D).filter (fun t => F t.1 t.2=(u,v))
    have incl : ∀ t ∈ Z, canon t ∈ Y := by
      intro t ht
      obtain ⟨a,b⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_image_of_mem _ a,b⟩
    exact (card_le_mul_card_image_of_maps_to incl 2
      (fun y _ => canon_cap Z y)).trans (Nat.mul_le_mul_left _ (few (u,v)))
  refine ⟨⟨D,F,fun x y => congrArg g (canon_swap x y),
      fun x hx y hy => (bound _ (mem x hx y hy)).1,ne,capacity⟩,rfl,?_,?_⟩
  · intro i hi j hj
    have q := mem i hi j hj
    change canon (g (canon (i,j))) = g (canon (i,j))
    unfold g;split
    · exact (canon_ok _ (mem_image_of_mem _ (h₀ _ (mem_product.mp (canon_ok _ q).1).1 _ (mem_product.mp (canon_ok _ q).1).2).1)).2
    exact (canon_ok _ (keep _ q).1).2
  intro x hx y hy
  have h := (bound _ (mem x hx y hy)).2.2
  change p.Cheap M (8*r) (x+y-((g (canon (x,y))).1+(g (canon (x,y))).2))
  have e : (canon (x,y)).1+(canon (x,y)).2=x+y := by
    rcases canon_cases (x,y) with e|e <;> rw [e]
    exact add_comm _ _
  rwa [e] at h

section
variable {p : Frame G} {A M D : Finset G} {r : ℕ}
theorem contract (st : Stage p A M D r) (N : Finset G) :
    ∃ D', D' ⊆ D ∧ Stage p A (M ∪ N) D' (32*r) ∧
        3*D'.card + (touched p M D N r).card ≤ 3*D.card := by
  let T := touched p M D N r
  have ok : ∀ i ∈ T, ∃ v ∈ D, v ≠ i ∧ p.Cheap (M ∪ N) (10*r) (i-v) :=
    fun _ h => (mem_filter.mp h).2
  choose! f hd ne he using ok
  obtain ⟨S,sub,size,safe⟩ := Greedy.remove_many T f
  have su : S ⊆ D := sub.trans (filter_subset _ _)
  have c := card_sdiff_add_card_eq_card su
  refine ⟨D \ S,sdiff_subset,⟨by have := st.pos;omega,?_,?_⟩,(by change 3*(_ : ℕ)+T.card ≤ _; omega)⟩
  · intro z hz
    obtain ⟨i,hi,cost⟩ := st.cover z hz
    by_cases inside : i ∈ S
    · have mem := sub inside
      refine ⟨f i,mem_sdiff.mpr ⟨hd _ mem,(safe _ inside).resolve_left
        (fun e => ne _ mem e)⟩,?_⟩
      rw [← sub_add_sub_cancel z i]
      exact ((cost.incl subset_union_left le_rfl).add (he _ mem)).incl Subset.rfl (by omega)
    exact ⟨i,mem_sdiff.mpr ⟨hi,inside⟩,cost.incl subset_union_left (by omega)⟩
  · intro x hx
    obtain ⟨z,hz,cost⟩ := st.supports x (mem_sdiff.mp hx).1
    exact ⟨z,hz,cost.incl subset_union_left (by omega)⟩

end
variable [Fintype G]
structure Boot (A M D : Finset G) (U L j : ℕ) : Prop where
  st : Stage (emptyFrame G) A M D (32^j)
  debit : U*j + 3*D.card ≤ 3*A.card
  count : L*M.card+3*D.card ≤ 3*A.card
  live : D ⊆ A

theorem maximal_stage (A : Finset G) (U L : ℕ) (up : 0 < U) :
    ∃ M D j, Boot A M D U L j ∧ ∀ N, Saturated (emptyFrame G) M D N (32^j) L →
      (touched (emptyFrame G) M D N (32^j)).card < U := by
  classical
  let candidates := (range (3*A.card+1)).filter fun j => ∃ M D, Boot A M D U L j
  have init : Boot A ∅ A U L 0 := by
    refine ⟨⟨by simp,fun z hz => ⟨z,hz,by rw [sub_self];exact Frame.zero _⟩,
      fun z hz => ⟨z,hz,by rw [sub_self];exact Frame.zero _⟩⟩,by simp,by simp,Subset.rfl⟩
  have zero : 0 ∈ candidates := mem_filter.mpr
    ⟨mem_range.mpr (by omega),∅,A,init⟩
  obtain ⟨j,hj,top⟩ := candidates.exists_max_image id ⟨_,zero⟩
  obtain ⟨_,M,D,boot⟩ := mem_filter.mp hj
  refine ⟨M,D,j,boot,?_⟩
  intro N sat
  by_contra! large
  obtain ⟨D',sub,ok,shrink⟩ := contract boot.st N
  have bill := sat.cost
  have d := boot.debit
  have c := boot.count
  have m : D.card ≤ A.card := by omega
  have steps : U*(j+1)+3*D'.card ≤ 3*A.card := by
    rw [Nat.mul_succ]; omega
  have change : Boot A (M ∪ N) D' U L (j+1) := by
    refine ⟨by rw [pow_succ'];exact ok,steps,?_,sub.trans boot.live⟩
    have h := Nat.mul_le_mul_left L (card_union_le M N)
    rw [mul_add] at h
    omega
  have bound : j+1 ≤ 3*A.card := by
    have e := Nat.le_mul_of_pos_left (j+1) up
    omega
  have bad : j+1 ≤ j := top _ (mem_filter.mpr
    ⟨mem_range.mpr (by omega : j+1 < 3*A.card+1),_,_,change⟩)
  omega
#print axioms Green27.Sparse.Tab.Strict.prepare
#print axioms Green27.Sparse.Tab.Strict.maximal_stage
end
end Green27.Sparse.Tab.Strict
