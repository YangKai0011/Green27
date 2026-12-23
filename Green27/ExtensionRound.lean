import Green27.MarkCost
import Green27.MixedSelect

namespace Green27.Sparse
open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace Frame
open scoped Classical

def Eligible (p : Frame G) (C M D : Finset G) (r : ℕ) (x : G) :=
  p.Given C M (7*r) x ∨ ∃ v ∈ D, v ≠ x ∧ p.Cheap M (7*r) (x-v)

variable {p : Frame G} {A C M D : Finset G} {r : ℕ}

noncomputable def served (p : Frame G) (C M D : Finset G) (r : ℕ) (B : Finset G) :=
    D.filter (p.Eligible C (M ∪ B) D r)

structure Partial (p : Frame G) (A C M D : Finset G) (r : ℕ) : Prop where
  zero : 0 ∈ C
  pos : 1 ≤ r
  covers : ∀ z ∈ A, p.Given C M r z ∨ ∃ d ∈ D, p.Cheap M r (z-d)
  real : ∀ d ∈ D, ∃ z ∈ A, p.Cheap M r (z-d)

def Bridge (p : Frame G) (C M D : Finset G) (r : ℕ) (i j : G)
    (B : Finset G) :=
  Mixed.SmallSet D C B ∧
   ∀ N, B ⊆ N → (j ∈ N → i ∈ p.served C M D r N) ∧
                  (i ∈ N → j ∈ p.served C M D r N)

theorem Eligible.enlarge {B : Finset G} {i : G} (e : p.Eligible C M D r i) :
    p.Eligible C (M ∪ B) D r i := by
  rcases e with h|⟨v,a,b,h⟩
  · exact Or.inl (h.mono Subset.rfl subset_union_left le_rfl)
  exact Or.inr ⟨v,a,b,h.incl subset_union_left le_rfl⟩

theorem bridge_from {i j x : G} (hi : i ∈ D) (hj : j ∈ D)
    (pos : 1 ≤ r) (hx : x ∈ D)
    (e : (∃ w ∈ C, ∃ z ∈ C, p.Cheap M (4*r) (i+j-(x+(w+z)))) ∨
       ∃ v ∈ D, v ≠ i ∧ v ≠ j ∧ p.Cheap M (4*r) (i+j-(x+v))) :
    p.Bridge C M D r i j {x} := by
  refine ⟨⟨singleton_nonempty _,Or.inl ⟨by simp,singleton_subset_iff.mpr hx⟩⟩,?_⟩
  intro N xs
  have a := p.mark (mem_union_right M (singleton_subset_iff.mp xs))
  have move (t u : G) (ht : t ∈ D) (hu : u ∈ N) (sum : t+u=i+j)
      (tv : ∀ v, v ≠ i → v ≠ j → v ≠ t) : t ∈ p.served C M D r N := by
    have shift := a.sub (p.mark (mem_union_right M hu))
    apply mem_filter.mpr
    refine ⟨ht,?_⟩
    rcases e with ⟨w,hw,z,hz,h⟩|⟨v,hv,vi,vj,h⟩
    · refine Or.inl ⟨w,hw,z,hz,?_⟩
      rw [show t-(w+z) = i+j-(x+(w+z))+(x-u) by rw [←sum];abel]
      exact ((h.incl subset_union_left le_rfl).add shift).incl Subset.rfl (by omega)
    · refine Or.inr ⟨v,hv,tv v vi vj,?_⟩
      rw [show t-v=i+j-(x+v)+(x-u) by rw [←sum];abel]
      exact ((h.incl subset_union_left le_rfl).add shift).incl Subset.rfl (by omega)
  exact ⟨fun h => move _ _ hi h rfl (fun _ e _ => e),
    fun h => move _ _ hj h (add_comm j i) (fun _ _ e => e)⟩

theorem four_choice (W : Finset G) {a b c d : G}
    (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hd : d ∈ C) :
    ∃ x ∈ C, ∃ y ∈ C, ∃ z ∈ C, ∃ w ∈ C, a+b+(c+d)=x+y+(z+w) ∧
      ({x,y} ⊆ W ∨ Disjoint ({x,y} : Finset G) W) := by
  have pair (x y : G) (e : x ∈ W ↔ y ∈ W) :
      ({x,y} ⊆ W ∨ Disjoint ({x,y} : Finset G) W) := by
    by_cases h : x ∈ W
    · exact Or.inl (insert_subset h (singleton_subset_iff.mpr (e.mp h)))
    · exact Or.inr (by simp [h,show y ∉ W from mt e.mpr h])
  by_cases ab : a ∈ W ↔ b ∈ W
  · exact ⟨a,ha,b,hb,c,hc,d,hd,rfl,pair a b ab⟩
  by_cases ac : a ∈ W ↔ c ∈ W
  · exact ⟨a,ha,c,hc,b,hb,d,hd,by abel,pair a c ac⟩
  exact ⟨b,hb,c,hc,a,ha,d,hd,by abel,pair b c (by tauto)⟩

theorem bridge_pair {i j x y z w : G} (hi : i ∈ D) (hj : j ∈ D) (pos : 1 ≤ r)
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) (hw : w ∈ C)
    (err : p.Cheap M (4*r) (i+j-(x+y+(z+w)))) : p.Bridge C M D r i j {x,y} := by
  have cap : ({x,y} : Finset G).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  refine ⟨⟨insert_nonempty _ _,Or.inr ⟨cap,insert_subset hx (singleton_subset_iff.mpr hy)⟩⟩,?_⟩
  intro N sub
  have a := p.mark (mem_union_right M (sub (mem_insert_self _ _)))
  have b := p.mark (mem_union_right M (sub (mem_insert_of_mem (mem_singleton_self y))))
  have move (t u : G) (ht : t ∈ D) (hu : u ∈ N) (sum : t+u=i+j) :
      t ∈ p.served C M D r N := by
    have bonus := (a.add b).sub (p.mark (mem_union_right M hu))
    refine mem_filter.mpr ⟨ht,Or.inl ⟨z,hz,w,hw,?_⟩⟩
    rw [show t-(z+w) = i+j-(x+y+(z+w))+(x+y-u) by rw [←sum]; abel]
    exact ((err.incl subset_union_left le_rfl).add bonus).incl Subset.rfl (by omega)
  exact ⟨fun h => move _ _ hi h rfl, fun h => move _ _ hj h (add_comm j i)⟩
end Frame
#print axioms Frame.bridge_pair

namespace Frame
open scoped Classical
variable {p : Frame G} {A C M D : Finset G} {r : ℕ}

def Orders (p : Frame G) (M : Finset G) (r : ℕ) :=
  ∃ t : Turn G, ∀ x, p.Cheap M r x → |t.f x| < 1/4

theorem Partial.action (st : p.Partial A C M D r) (nus : NoUniqueSums A)
    (ord : p.Orders M r) {i j : G} (hi : i ∈ D) (hj : j ∈ D)
    (im : ¬p.Eligible C M D r i) (jm : ¬p.Eligible C M D r j)
    (W : Finset G) (notServed : j ∉ p.served C M D r (insert i W)) :
    Mixed.Supply D C (p.served C M D r) i j W := by
  classical
  obtain ⟨t,sm⟩ := ord
  have peak (x) (hx : x ∈ D) :
      ∃ z ∈ A, p.Cheap M r (z-x) ∧ ∀ w ∈ A, p.Cheap M r (w-x) →
        t.f (w-x) ≤ t.f (z-x) := by
    let S := A.filter fun z => p.Cheap M r (z-x)
    obtain ⟨z,hz,c⟩ := st.real _ hx
    obtain ⟨w,hw,top⟩ := S.exists_max_image (fun w => t.f (w-x))
      ⟨z,mem_filter.mpr ⟨hz,c⟩⟩
    exact ⟨w,(mem_filter.mp hw).1,(mem_filter.mp hw).2,
      fun v hv he => top v (mem_filter.mpr ⟨hv,he⟩)⟩
  obtain ⟨a,ha,fa,ma⟩ := peak _ hi
  obtain ⟨b,hb,fb,mb⟩ := peak _ hj
  obtain ⟨z,hz,w,hw,sum,alt⟩ := nus.2 a ha b hb
  have serve {B : Finset G} (bridge : p.Bridge C M D r i j B)
      (cases : B ⊆ W ∨ Disjoint B W) :
      Mixed.Supply D C (p.served C M D r) i j W := by
    rcases cases with sub|dis
    · exact (notServed ((bridge.2 _ (sub.trans (subset_insert i W))).2 (mem_insert_self _ _))).elim
    exact ⟨B,bridge.1,dis,fun N u v => (bridge.2 N v).1 u⟩
  have cancel {d e : G} (l : p.Cheap M r (z-d)) (k : p.Cheap M r (w-e)) :
      p.Cheap M (4*r) (i+j-(d+e)) := by
    rw [show i+j-(d+e)=z-d+(w-e)-(a-i+(b-j)) by
      rw [sub_add_sub_comm,←sum]; abel]
    exact ((l.add k).sub (fa.add fb)).incl Subset.rfl (by omega)
  have fromMark (d : G) (hd : d ∈ D) (br : p.Bridge C M D r i j {d}) :=
    serve br (by by_cases e : d ∈ W
                 · exact Or.inl (singleton_subset_iff.mpr e)
                 · exact Or.inr (by simp [e]))
  rcases st.covers z hz with ⟨a',aC,b',bC,old⟩|⟨u,hu,zu⟩ <;>
    rcases st.covers w hw with ⟨c',cC,d',dC,old'⟩|⟨v,hv,wv⟩
  · obtain ⟨x,hx,y,hy,z',hz',w',hw',eq,good⟩ := four_choice W aC bC cC dC
    have cost := cancel old old'
    rw [eq] at cost
    exact serve (bridge_pair hi hj st.pos hx hy hz' hw' cost) good
  · have cost := cancel old wv
    rw [add_comm (a'+b') v] at cost
    exact fromMark _ hv (bridge_from hi hj st.pos hv (Or.inl ⟨a',aC,b',bC,cost⟩))
  · exact fromMark _ hu (bridge_from hi hj st.pos hu (Or.inl ⟨c',cC,d',dC,cancel zu old'⟩))
  have ab := cancel zu wv
  have val {x y} (hx : x ∈ A) (hy : y ∈ A) (fx : p.Cheap M r (x-i))
      (fy : p.Cheap M r (y-j)) (e : a+b=x+y) : a=x ∧ b=y :=
    MergedHigh.maximal_offsets t.f t.inj t.four i j a b x y e
      (sm _ fa) (sm _ fb) (sm _ fx) (sm _ fy) (ma x hx fx) (mb y hy fy)
  have vi : v ≠ i := by
    intro e
    subst v
    rw [show i+j-(u+i)=j-u by abel] at ab
    by_cases eq : u=j
    · subst u
      exact alt (Or.inr (val hw hz wv zu (sum.trans (add_comm _ _))))
    exact jm (Or.inr ⟨u,hu,eq,ab.incl Subset.rfl (by omega)⟩)
  have vj : v ≠ j := by
    intro e
    subst v
    rw [show i+j-(u+j)=i-u by abel] at ab
    by_cases eq : u=i
    · subst u
      exact alt (Or.inl (val hz hw zu wv sum))
    exact im (Or.inr ⟨u,hu,eq,ab.incl Subset.rfl (by omega)⟩)
  exact fromMark _ hu (bridge_from hi hj st.pos hu (Or.inr ⟨v,hv,vi,vj,ab⟩))
end Frame
#print axioms Frame.Partial.action

namespace Frame
open scoped Classical
variable [Fintype G] {p : Frame G} {A C M D : Finset G} {r l q t : ℕ}

theorem Partial.step (st : p.Partial A C M D r) (nus : NoUniqueSums A)
    (ord : p.Orders M r) (big : 8 ≤ D.card)
    (budget : Mixed.Budget D.card D.card C.card l q t) :
    ∃ N R : Finset G, N.card ≤ M.card+17*l ∧ 24*R.card ≤ 23*D.card ∧
      p.Partial A C N R (8*r) := by
  classical
  let T := D.filter (p.Eligible C M D r)
  have all : ∃ B : Finset G, B.card ≤ 17*l ∧ D.card ≤ 8*(p.served C M D r B).card := by
    by_cases many : D.card ≤ 8*T.card
    · refine ⟨∅,by simp,?_⟩
      simpa [T,served] using many
    let S := D \ T
    have count : S.card + T.card = D.card := card_sdiff_add_card_eq_card (filter_subset _ _)
    have less : S.card ≤ D.card := card_le_card sdiff_subset
    have lighter : Mixed.Budget S.card D.card C.card l q t := by
      refine ⟨budget.pos,budget.pq,budget.pt,budget.simple,budget.two,?_,?_⟩
      · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr less)
          (Nat.cast_nonneg _)) budget.room₁
      · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr less)
          (Nat.cast_nonneg _)) budget.room₂
    have no (i : G) (h : i ∈ S) : ¬p.Eligible C M D r i :=
      fun e => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,e⟩)
    obtain ⟨B,hb,h⟩ := Mixed.serve S D C (p.served C M D r) (by omega) lighter
      (fun i hi j hj _ => st.action nus ord (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 (no i hi) (no j hj))
    exact ⟨B,hb,by omega⟩
  obtain ⟨B,hb,h⟩ := all
  let U := p.served C M D r B
  let N := M ∪ B
  have sel : ∀ i ∈ U, ∃ y : G, (y=i → p.Given C N (7*r) i) ∧
      (y ≠ i → y ∈ D ∧ p.Cheap N (7*r) (i-y)) := by
    intro i hi
    rcases (mem_filter.mp hi).2 with a|⟨v,hv,b,c⟩
    · exact ⟨i,fun _ => a,fun e => (e rfl).elim⟩
    exact ⟨v,fun e => (b e).elim,fun _ => ⟨hv,c⟩⟩
  choose! next done jump using sel
  obtain ⟨S,hs,c,safe⟩ := Greedy.remove_many U next
  have sub : S ⊆ D := hs.trans (filter_subset _ _)
  have e := card_sdiff_add_card_eq_card sub
  change D.card ≤ 8*U.card at h
  have cost : N.card ≤ M.card + 17*l := (card_union_le _ _).trans (by omega)
  have le : r ≤ 8*r := by omega
  refine ⟨N,D \ S,cost,by omega,st.zero,st.pos.trans le,?_,?_⟩
  · intro z hz
    rcases st.covers z hz with g|⟨x,hx,fine⟩
    · exact Or.inl (g.mono Subset.rfl subset_union_left le)
    have f : p.Cheap N r (z-x) := fine.incl subset_union_left le_rfl
    by_cases ins : x ∈ S
    · rcases safe x ins with same|out
      · left
        have bound := (done x (hs ins) same).translation f
        rwa [show r+7*r=8*r by omega] at bound
      · have diff : next x ≠ x := fun e => out (e.symm ▸ ins)
        obtain ⟨inside,g⟩ := jump x (hs ins) diff
        refine Or.inr ⟨next x,mem_sdiff.mpr ⟨inside,out⟩,?_⟩
        rw [← sub_add_sub_cancel z x (next x)]
        exact (f.add g).incl Subset.rfl (by omega)
    exact Or.inr ⟨x,mem_sdiff.mpr ⟨hx,ins⟩,f.incl Subset.rfl le⟩
  · intro z hz
    obtain ⟨y,hy,b⟩ := st.real _ (mem_sdiff.mp hz).1
    exact ⟨y,hy,b.incl subset_union_left le⟩

end Frame
#print axioms Frame.Partial.step

namespace Frame
variable [Fintype G] {p : Frame G} {A C M D : Finset G} {r l q t : ℕ}

theorem Partial.finishWords (st : p.Partial A C M D r)
    (low : D.card < 8) (bound : C.card + 8 ≤ (A.card:ℝ)^Field.alphabetExp) :
    ∃ C' : Finset G, (C'.card:ℝ) ≤ (A.card:ℝ)^Field.alphabetExp ∧
       Representation A C' p.B (p.S ∪ M) (p.b*r) (p.s*r) := by
  refine ⟨C ∪ D, le_trans ?_ bound,?_⟩
  · exact_mod_cast ((card_union_le C D).trans (by omega) : (C ∪ D).card ≤ C.card + 8)
  intro x hx
  have ok : p.Given (C ∪ D) M r x := by
    rcases st.covers _ hx with h|⟨v,hv,c⟩
    · exact h.mono subset_union_left Subset.rfl le_rfl
    exact ⟨v,mem_union_right _ hv,0,mem_union_left _ st.zero,by simpa using c⟩
  obtain ⟨u,hu,v,hv,a,b,fa,fb,e⟩ := ok
  exact ⟨u,hu,v,hv,a,b,fa,fb,by rw [← e]; abel⟩

theorem Partial.iter (nus : NoUniqueSums A) (h : ℕ)
    (st : p.Partial A C M D r) (lim : D.card*23^h < 8*24^h)
    (budget : Mixed.Budget D.card D.card C.card l q t)
    (order : ∀ N : Finset G, N.card ≤ M.card + h*(17*l) → p.Orders N (r*8^h)) :
    ∃ N R : Finset G, N.card ≤ M.card + h*(17*l) ∧ R.card < 8 ∧
      p.Partial A C N R (r*8^h) := by
  induction h generalizing r M D with
  | zero =>
    simp only [pow_zero,mul_one,zero_mul,add_zero] at *
    exact ⟨M,D,le_rfl,lim,st⟩
  | succ j ih =>
    have stepPow : r ≤ r*8^(j+1) := Nat.le_mul_of_pos_right _ (by positivity)
    by_cases lt : D.card < 8
    · refine ⟨M,D,by omega,lt,st.zero,st.pos.trans stepPow,?_,?_⟩
      · intro x hx
        rcases st.covers _ hx with a|⟨y,hy,b⟩
        · exact Or.inl (a.mono Subset.rfl Subset.rfl stepPow)
        exact Or.inr ⟨y,hy,b.incl Subset.rfl stepPow⟩
      · intro y hy
        obtain ⟨z,hz,f⟩ := st.real _ hy
        exact ⟨z,hz,f.incl Subset.rfl stepPow⟩
    obtain ⟨t₀,ok⟩ := order M (by omega)
    have ord : p.Orders M r :=
      ⟨t₀,fun x hx => ok x (hx.incl Subset.rfl stepPow)⟩
    obtain ⟨N,R,cost,shrink,new⟩ := st.step nus ord (le_of_not_gt lt) budget
    have count : R.card*23^j < 8*24^j := by
      rw [pow_succ,pow_succ] at lim
      suffices e : 24*(R.card*23^j) < 24*(8*24^j) by omega
      nlinarith only [lim,Nat.mul_le_mul_right (23^j) shrink]
    have le : R.card ≤ D.card := by omega
    have budget' : Mixed.Budget R.card R.card C.card l q t := by
      refine ⟨budget.pos,budget.pq,budget.pt,le.trans budget.simple,budget.two,?_,?_⟩
      · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le)
          (Nat.cast_nonneg _)) budget.room₁
      · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le)
          (Nat.cast_nonneg _)) budget.room₂
    rw [show r*8^(j+1) = 8*r*8^j by rw [pow_succ];ring, Nat.succ_mul] at order ⊢
    obtain ⟨N',R',cn,cr,e⟩ := ih new count budget' (fun X c => order X (by omega))
    exact ⟨N',R',by omega,cr,e⟩

end Frame
#print axioms Frame.Partial.iter
#print axioms Frame.Partial.finishWords

end Green27.Sparse
