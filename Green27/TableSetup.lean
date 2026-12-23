import Green27.Extension41

namespace Green27.Sparse
open Finset

namespace Tab
open scoped Classical

theorem rotate {V : Type*} [DecidableEq V] (S : Finset V) :
    ∃ g : V → V, (∀ x ∈ S, g x ∈ S) ∧ Set.InjOn g ↑S ∧
       (∀ x ∈ S, g x = x → S.card ≤ 1) := by
  classical
  by_cases low : S.card ≤ 1
  · exact ⟨id,fun _ e => e,fun _ _ _ _ e => e,fun _ _ _ => low⟩
  letI : NeZero S.card := ⟨by omega⟩
  let E : S ≃ ZMod S.card := Fintype.equivOfCardEq (by rw [ZMod.card,Fintype.card_coe])
  let f := fun x : V => if e : x ∈ S then (E.symm (E ⟨x,e⟩+1)).val else x
  have eq (x : V) (e : x ∈ S) : f x = (E.symm (E ⟨x,e⟩+1)).val := by simp [f,e]
  refine ⟨f,fun x e => by rw [eq x e]; exact Subtype.property _,?_,?_⟩
  · intro x hx y hy h
    rw [eq _ hx,eq _ hy] at h
    have e := E.symm.injective (Subtype.ext h)
    exact congrArg Subtype.val (E.injective (add_right_cancel e))
  · intro x hx e
    rw [eq _ hx] at e
    have h : E.symm (E ⟨x,hx⟩+1) = ⟨x,hx⟩ := Subtype.ext e
    have k := congrArg E h
    rw [Equiv.apply_symm_apply] at k
    have hone : (1:ZMod S.card) = 0 := add_left_cancel (k.trans (add_zero _).symm)
    have dvd := (ZMod.natCast_eq_zero_iff 1 S.card).mp (by simpa using hone)
    exact Nat.le_of_dvd (by decide) dvd

theorem cycle_map {V W : Type*} [DecidableEq V] [DecidableEq W]
    (I : Finset V) (f : V → W) :
    ∃ c : V → V, (∀ x ∈ I, c x ∈ I ∧ f (c x)=f x) ∧ Set.InjOn c ↑I ∧
      (∀ x ∈ I, c x=x → ∀ y ∈ I, f y=f x → y=x) := by
  classical
  let fibre := fun w => I.filter fun x => f x=w
  choose g inside inj fixed using fun w => rotate (fibre w)
  have mem (x) (hx : x ∈ I) : x ∈ fibre (f x) := mem_filter.mpr ⟨hx,rfl⟩
  let c := fun x => g (f x) x
  have keeps (x) (hx : x ∈ I) : c x ∈ I ∧ f (c x)=f x :=
    mem_filter.mp (inside _ x (mem x hx))
  refine ⟨c,keeps,?_,?_⟩
  · intro x hx y hy h
    have eq := (keeps _ hx).2.symm.trans ((congrArg f h).trans (keeps _ hy).2)
    unfold c at h
    rw [eq] at h
    exact inj (f y) (x₁:=x) (show x ∈ fibre (f y) from mem_filter.mpr ⟨hx,eq⟩) (mem y hy) h
  · intro x hx fix y hy he
    exact card_le_one.mp (fixed _ x (mem _ hx) fix) y (mem_filter.mpr ⟨hy,he⟩) x (mem _ hx)

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Both orientations of an input share an ordered output.
We keep a constant bound per ordered output instead of sorting it. -/
structure Table (G : Type*) [AddCommGroup G] [DecidableEq G] where
  D : Finset G
  f : G → G → G × G
  sym : ∀ i j, f i j = f j i
  output : ∀ i ∈ D, ∀ j ∈ D, f i j ∈ D ×ˢ D
  different : ∀ i ∈ D, ∀ j ∈ D, ¬SamePair i j (f i j).1 (f i j).2
  capacity : ∀ u v, ((D ×ˢ D).filter fun t => f t.1 t.2 = (u,v)).card ≤ 4

/-- The equality in a row has only the initial fine error. -/
def Accurate (T : Table G) (p : Frame G) (M : Finset G) (r : ℕ) :=
  ∀ i ∈ T.D, ∀ j ∈ T.D, p.Cheap M r (i+j-((T.f i j).1+(T.f i j).2))

def rawPair (D : Finset G) (f : G × G → G × G) (p : Frame G)
    (M : Finset G) (r : ℕ) :=
  ∀ i ∈ D, ∀ j ∈ D, f (i,j) ∈ D ×ˢ D ∧ ¬SamePair i j (f (i,j)).1 (f (i,j)).2 ∧
    p.Cheap M (4*r) (i+j-((f (i,j)).1+(f (i,j)).2))

structure Stage (p : Frame G) (A M D : Finset G) (r : ℕ) : Prop where
  pos : 1 ≤ r
  cover : ∀ z ∈ A, ∃ i ∈ D, p.Cheap M r (z-i)
  supports : ∀ i ∈ D, ∃ z ∈ A, p.Cheap M r (z-i)

theorem stage_rows {A M D : Finset G} {p : Frame G} {r : ℕ}
    (nus : NoUniqueSums A) (s : Stage p A M D r) (ord : p.Orders M r) :
    ∃ f, rawPair D f p M r := by
  classical
  obtain ⟨t,sm⟩ := ord
  have peak (x) (hx : x ∈ D) :
      ∃ z ∈ A, p.Cheap M r (z-x) ∧ ∀ w ∈ A, p.Cheap M r (w-x) →
        t.f (w-x) ≤ t.f (z-x) := by
    let S := A.filter fun z => p.Cheap M r (z-x)
    obtain ⟨z,hz,c⟩ := s.supports _ hx
    obtain ⟨w,hw,top⟩ := S.exists_max_image (fun w => t.f (w-x))
      ⟨z,mem_filter.mpr ⟨hz,c⟩⟩
    exact ⟨w,(mem_filter.mp hw).1,(mem_filter.mp hw).2,
      fun v hv he => top v (mem_filter.mpr ⟨hv,he⟩)⟩
  have existsRule (ij : G × G) (inside : ij ∈ D ×ˢ D) :
      ∃ t : G × G, t ∈ D ×ˢ D ∧ ¬SamePair ij.1 ij.2 t.1 t.2 ∧
        p.Cheap M (4*r) (ij.1+ij.2-(t.1+t.2)) := by
    rcases ij with ⟨i,j⟩
    obtain ⟨hi,hj⟩ := mem_product.mp inside
    obtain ⟨a,ha,fa,ma⟩ := peak _ hi
    obtain ⟨b,hb,fb,mb⟩ := peak _ hj
    obtain ⟨z,hz,w,hw,he,hd⟩ := nus.2 a ha b hb
    obtain ⟨u,hu,zu⟩ := s.cover z hz
    obtain ⟨v,hv,wv⟩ := s.cover w hw
    have val {x y} (hx : x ∈ A) (hy : y ∈ A) (fx : p.Cheap M r (x-i))
        (fy : p.Cheap M r (y-j)) (e : a+b=x+y) : a=x ∧ b=y :=
      MergedHigh.maximal_offsets t.f t.inj t.four i j a b x y e
        (sm _ fa) (sm _ fb) (sm _ fx) (sm _ fy) (ma x hx fx) (mb y hy fy)
    refine ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,?_,?_⟩
    · change ¬ SamePair i j u v
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact hd (Or.inl (val hz hw zu wv he))
      · exact hd (Or.inr (val hw hz wv zu (he.trans (add_comm _ _))))
    · change p.Cheap M (4*r) (i+j-(u+v))
      rw [show i+j-(u+v)=z-u+(w-v)-(a-i+(b-j)) by rw [sub_add_sub_comm,←he]; abel]
      exact ((zu.add wv).sub (fa.add fb)).incl Subset.rfl (by omega)
  choose! f hf using existsRule
  exact ⟨f,fun i hi j hj => hf _ (mem_product.mpr ⟨hi,hj⟩)⟩
end Tab
#print axioms Tab.stage_rows
#print axioms Tab.cycle_map

namespace Tab
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

noncomputable def canon [Fintype G] (t : G × G) : G × G :=
  if Fintype.equivFin G t.1 ≤ Fintype.equivFin G t.2 then t else t.swap

theorem canon_cases [Fintype G] (t : G × G) : canon t = t ∨ canon t = t.swap := by
  unfold canon
  split <;> simp

theorem canon_swap [Fintype G] (x y : G) : canon (x,y) = canon (y,x) := by
  rcases lt_trichotomy (Fintype.equivFin G x) (Fintype.equivFin G y) with a|a|a
  · simp [canon,a.le,not_le.mpr a]
  · rw [(Fintype.equivFin G).injective a]
  · simp [canon,a.le,not_le.mpr a]

theorem canon_same [Fintype G] {s t : G × G} (e : SamePair s.1 s.2 t.1 t.2) :
    canon s = canon t := by
  rcases s with ⟨x,y⟩
  rcases t with ⟨z,w⟩
  change SamePair x y z w at e
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact canon_swap _ _

theorem canon_ok [Fintype G] {D : Finset G} (s : G × G) (h : s ∈ (D ×ˢ D).image canon) :
    s ∈ D ×ˢ D ∧ canon s = s := by
  obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp h
  rcases canon_cases (x,y) with e|e
  · rw [e]; exact ⟨hx,e⟩
  · rw [e]
    exact ⟨mem_product.mpr (mem_product.mp hx).symm,(canon_swap _ _).symm.trans e⟩

theorem canon_cap [Fintype G] (S : Finset (G × G)) (a : G × G) :
    (S.filter (fun t => canon t=a)).card ≤ 2 := by
  have sub : (S.filter (fun t => canon t=a)) ⊆ {a,a.swap} := by
    intro t ht
    have eq := (mem_filter.mp ht).2
    rw [mem_insert,mem_singleton,←eq]
    rcases canon_cases t with e|e
    · exact Or.inl e.symm
    · exact Or.inr (by rw [e,Prod.swap_swap])
  exact (card_le_card sub).trans card_le_two

/-- Cycle on unordered input representatives. Each *ordered* output value
has at most four preimages among ordered inputs. -/
theorem prepare [Fintype G] {A D M : Finset G} {r : ℕ} {p : Frame G}
    (nus : NoUniqueSums A) (st : Stage p A M D r) (ord : p.Orders M r) :
    ∃ T : Table G, T.D = D ∧ Accurate T p M (8*r) := by
  classical
  obtain ⟨f,good⟩ := stage_rows nus st ord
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
      fun x hx y hy => (bound _ (mem x hx y hy)).1,ne,capacity⟩,rfl,?_⟩
  intro x hx y hy
  have h := (bound _ (mem x hx y hy)).2.2
  change p.Cheap M (8*r) (x+y-((g (canon (x,y))).1+(g (canon (x,y))).2))
  have e : (canon (x,y)).1+(canon (x,y)).2=x+y := by
    rcases canon_cases (x,y) with e|e <;> rw [e]
    exact add_comm _ _
  rwa [e] at h

end Tab
#print axioms Tab.prepare

namespace Tab
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

noncomputable def touched (p : Frame G) (M D N : Finset G) (r : ℕ) :=
  D.filter (fun i => ∃ v ∈ D, v ≠ i ∧ p.Cheap (M ∪ N) (10*r) (i-v))

structure Saturated (p : Frame G) (M D N : Finset G) (r L : ℕ) : Prop where
  cost : L*N.card ≤ (touched p M D N r).card
  best : ∀ B, L*B.card ≤ (touched p M D B r).card →
      (touched p M D B r).card ≤ (touched p M D N r).card

theorem saturate [Fintype G] (p : Frame G) (M D : Finset G) (r L : ℕ) :
    ∃ N, Saturated p M D N r L := by
  classical
  let c := fun B => (touched p M D B r).card
  let F := (univ : Finset (Finset G)).filter (fun B => L*B.card ≤ c B)
  have h : ∅ ∈ F := by simp [F]
  obtain ⟨N,hn,max⟩ := F.exists_max_image c ⟨_,h⟩
  exact ⟨N,(mem_filter.mp hn).2,fun B e => max B (mem_filter.mpr ⟨mem_univ _,e⟩)⟩

variable {p : Frame G} {A M D N : Finset G} {r L : ℕ}

theorem Saturated.noGain (h : Saturated p M D N r L)
    {J W : Finset G}
    (fresh : J ⊆ D \ touched p M D N r)
    (success : ∀ j ∈ J, ∃ v ∈ D, v ≠ j ∧ p.Cheap (M ∪ W) (10*r) (j-v)) :
    J.card ≤ L*W.card := by
  by_contra! many
  let T := touched p M D N r
  have sub : T ∪ J ⊆ touched p M D (N ∪ W) r := by
    intro x hx
    apply mem_filter.mpr
    rcases mem_union.mp hx with g|g
    · obtain ⟨inD,v,hv,ne,act⟩ := mem_filter.mp g
      exact ⟨inD,v,hv,ne,act.incl (union_subset_union Subset.rfl subset_union_left) le_rfl⟩
    obtain ⟨v,hv,ne,act⟩ := success x g
    exact ⟨(mem_sdiff.mp (fresh g)).1,v,hv,ne,
      act.incl (union_subset_union Subset.rfl subset_union_right) le_rfl⟩
  have dis : Disjoint T J := disjoint_left.mpr (fun _ hx hj => (mem_sdiff.mp (fresh hj)).2 hx)
  have c := card_le_card sub
  rw [card_union_of_disjoint dis] at c
  have a := Nat.mul_le_mul_left L (card_union_le N W)
  rw [mul_add] at a
  have k : L*N.card ≤ T.card := h.cost
  have max : (touched p M D (N ∪ W) r).card ≤ T.card := h.best _ (by omega)
  omega

/-- One simultaneous contraction, possibly using several types of rows. -/
theorem contract (st : Stage p A M D r) (N : Finset G) :
    ∃ D', Stage p A (M ∪ N) D' (32*r) ∧
        3*D'.card + (touched p M D N r).card ≤ 3*D.card := by
  let T := touched p M D N r
  have ok : ∀ i ∈ T, ∃ v ∈ D, v ≠ i ∧ p.Cheap (M ∪ N) (10*r) (i-v) :=
    fun _ h => (mem_filter.mp h).2
  choose! f hd ne he using ok
  obtain ⟨S,sub,size,safe⟩ := Greedy.remove_many T f
  have su : S ⊆ D := sub.trans (filter_subset _ _)
  have c := card_sdiff_add_card_eq_card su
  refine ⟨D \ S,⟨by have := st.pos;omega,?_,?_⟩,(by change 3*(_ : ℕ)+T.card ≤ _; omega)⟩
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

end Tab
#print axioms Tab.contract

namespace Tab
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace Table
variable (T : Table G)

def row (i j u v : G) : Prop := T.f i j = (u,v) ∨ T.f i j = (v,u)
def has (i j u : G) : Prop := (T.f i j).1=u ∨ (T.f i j).2=u
noncomputable def col (I : Finset G) (i u : G) := I.filter fun j => T.has i j u

theorem row.out {T : Table G} {i j u v : G} (h : T.row i j u v)
    (hi : i ∈ T.D) (hj : j ∈ T.D) : u ∈ T.D ∧ v ∈ T.D := by
  have a := T.output _ hi _ hj
  rcases h with e|e <;> rw [e] at a
  · exact mem_product.mp a
  exact (mem_product.mp a).symm

theorem row.rev {T : Table G} {i j u v : G} (h : T.row i j u v) : T.row j i u v := by
  unfold row
  rw [T.sym j i]
  exact h
theorem row.flip {T : Table G} {i j u v : G} (h : T.row i j u v) : T.row i j v u := h.symm
theorem row.mem {T : Table G} {i j u v : G} (h : T.row i j u v) : T.has i j u := by
  unfold has
  rcases h with e|e <;> simp [e]
theorem has.other {T : Table G} {i j u : G} (h : T.has i j u) : ∃ v, T.row i j u v := by
  rcases h with rfl|rfl
  · exact ⟨_,Or.inl (Prod.eta _).symm⟩
  exact ⟨_,Or.inr (Prod.eta _).symm⟩

theorem row.cost {T : Table G} {p : Frame G} {M : Finset G} {r : ℕ}
    {i j u v : G} (h : T.row i j u v)
    (valid : Accurate T p M r) (hi : i ∈ T.D) (hj : j ∈ T.D) :
    p.Cheap M r (i+j-(u+v)) := by
  have a := valid _ hi _ hj
  rcases h with e|e <;> rw [e] at a
  · exact a
  rw [add_comm u v]; exact a

theorem out_cap (u v : G) :
    ((T.D ×ˢ T.D).filter fun b => T.row b.1 b.2 u v).card ≤ 8 := by
  let R := T.D ×ˢ T.D
  have sub : (R.filter fun b => T.row b.1 b.2 u v) ⊆
      R.filter (fun b => T.f b.1 b.2 = (u,v)) ∪ R.filter (fun b => T.f b.1 b.2 = (v,u)) := by
    intro b hb
    obtain ⟨mem,e|e⟩ := mem_filter.mp hb
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,e⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem,e⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (T.capacity _ _) (T.capacity _ _)))

theorem incidence_cap (u : G) :
    ((T.D ×ˢ T.D).filter fun b => T.has b.1 b.2 u).card ≤ T.D.card*8 := by
  let g := fun v => (T.D ×ˢ T.D).filter (fun b => T.row b.1 b.2 u v)
  apply le_trans _ (card_biUnion_le_card_mul T.D g 8 (fun _ _ => T.out_cap _ _))
  apply card_le_card
  rintro ⟨i,j⟩ h
  obtain ⟨mem,hit⟩ := mem_filter.mp h
  obtain ⟨v,e⟩ := hit.other
  exact mem_biUnion.mpr ⟨v,(e.out (mem_product.mp mem).1 (mem_product.mp mem).2).2,
    mem_filter.mpr ⟨mem,e⟩⟩

theorem cap_col {p : Frame G} {M N : Finset G} {r L : ℕ}
    (valid : Accurate T p M (8*r)) (sat : Saturated p M T.D N r L)
    (pos : 1 ≤ r) (i : G) (hi : i ∈ T.D \ touched p M T.D N r)
    (u : G) : (T.col (T.D \ touched p M T.D N r) i u).card ≤ 2*L := by
  let I := T.D \ touched p M T.D N r
  have sub : I ⊆ T.D := sdiff_subset
  let W : Finset G := {i,u}
  have action : ∀ j ∈ T.col I i u, ∃ v ∈ T.D, v ≠ j ∧
      p.Cheap (M ∪ W) (10*r) (j-v) := by
    intro j hj
    obtain ⟨mem,hit⟩ := mem_filter.mp hj
    obtain ⟨v,row⟩ := hit.other
    have eq := row.cost valid (sub hi) (sub mem)
    have ne : v ≠ j := by
      rintro rfl
      have cost : p.Cheap M (8*r) (i-u) := by rwa [add_sub_add_right_eq_sub] at eq
      have diff : u ≠ i := by
        rintro rfl
        have dis := T.different _ (sub hi) _ (sub mem)
        rcases row with l|l <;> rw [l] at dis
        · exact dis (Or.inl ⟨rfl,rfl⟩)
        exact dis (Or.inr ⟨rfl,rfl⟩)
      exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨sub hi,u,
        (row.out (sub hi) (sub mem)).1,diff,cost.incl subset_union_left (by omega)⟩)
    refine ⟨v,(row.out (sub hi) (sub mem)).2,ne,?_⟩
    have a := p.mark (mem_union_right M (show i ∈ W by simp [W]))
    have b := p.mark (mem_union_right M (show u ∈ W by simp [W]))
    rw [show j-v = i+j-(u+v)+(u-i) by abel]
    exact ((eq.incl subset_union_left le_rfl).add (b.sub a)).incl Subset.rfl (by omega)
  exact (sat.noGain (filter_subset _ _) action).trans
    ((Nat.mul_le_mul_left L card_le_two).trans_eq (mul_comm _ _))

end Table
end Tab
#print axioms Tab.Table.cap_col

end Green27.Sparse
