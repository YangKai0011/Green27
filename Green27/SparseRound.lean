import Green27.SparseNormalize
import Green27.SparseGreedy

namespace Green27.Sparse
open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
open scoped Classical

structure Regime (G : Type*) [AddCommGroup G] where
  ok : Turn G → Prop
  bounded : ∀ t, ok t → t.Bounded
  τ : ℝ
  pos : 0 ≤ τ

namespace Regime
variable (p : Regime G)

def Fine (M : Finset G) (r : ℝ) (x : G) :=
  ∀ t : Turn G, p.ok t → t.Small M p.τ → |t.f x| ≤ r

variable {p : Regime G} {M N : Finset G} {r s : ℝ} {x y : G}

theorem Fine.mono (h : p.Fine M r x) (sub : M ⊆ N) (le : r ≤ s) :
    p.Fine N s x :=
  fun t ok sm => (h t ok (fun f hf => sm f (sub hf))).trans le

theorem Fine.add (h : p.Fine M r x) (k : p.Fine M s y) :
    p.Fine M (r+s) (x+y) := fun t ok sm =>
  (t.tri (p.bounded t ok) _ _).trans (add_le_add (h t ok sm) (k t ok sm))

theorem Fine.sub (h : p.Fine M r x) (k : p.Fine M s y) :
    p.Fine M (r+s) (x-y) := fun t ok sm =>
  (t.sub (p.bounded t ok) _ _).trans (add_le_add (h t ok sm) (k t ok sm))

theorem mark (p : Regime G) (h : x ∈ M) : p.Fine M p.τ x := fun _ _ s => s _ h

/-- Ordinary centres remain available after parking. Only the original
old points have the smaller direct estimate 1/16. -/
structure State (p : Regime G) (A M D U : Finset G) (r : ℝ) : Prop where
  sub : U ⊆ D
  covers : ∀ z ∈ A, p.Fine M (1/16) z ∨ ∃ d ∈ D, p.Fine M r (z-d)
  real : ∀ d ∈ D, ∃ z ∈ A, p.Fine M r (z-d)
  parked : ∀ d ∈ D, d ∉ U → p.Fine M (1/8+r) d
  room : p.τ ≤ r

variable {A D U : Finset G}
def Movable (p : Regime G) (M D : Finset G) (r : ℝ) (x : G) :=
  p.Fine M (1/8+7*r) x ∨ ∃ v ∈ D, v ≠ x ∧ p.Fine M (7*r) (x-v)

theorem Movable.more (h : p.Movable M D r x) (e : M ⊆ N) :
    p.Movable N D r x := by
  rcases h with h|⟨v,hv,ne,h⟩
  · exact Or.inl (h.mono e le_rfl)
  exact Or.inr ⟨v,hv,ne,h.mono e le_rfl⟩

def Rule (p : Regime G) (M D : Finset G) (r : ℝ) (i j u : G) :=
  p.Fine M (1/8+4*r) (i+j-u) ∨
  ∃ v ∈ D, v ≠ i ∧ v ≠ j ∧ p.Fine M (4*r) (i+j-(u+v))

theorem Rule.fire {i j u : G} (rule : p.Rule M D r i j u)
    (room : p.τ ≤ r) (sub : M ⊆ N) (mj : j ∈ N) (mu : u ∈ N) : p.Movable N D r i := by
  have b := (p.mark mu).sub (p.mark mj)
  have pos := p.pos
  rcases rule with h|⟨v,hv,ni,_,h⟩
  · left
    rw [show i = (i+j-u)+(u-j) by abel]
    exact ((h.mono sub le_rfl).add b).mono Subset.rfl (by linarith)
  refine Or.inr ⟨v,hv,ni,?_⟩
  rw [show i-v = (i+j-(u+v))+(u-j) by abel]
  exact ((h.mono sub le_rfl).add b).mono Subset.rfl (by linarith)

theorem Rule.rev {i j u : G} (rule : p.Rule M D r i j u) : p.Rule M D r j i u := by
  unfold Rule
  rw [add_comm j i]
  rcases rule with h|⟨v,hv,a,b,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨v,hv,b,a,h⟩

theorem State.rule (st : p.State A M D U r) (nus : NoUniqueSums A)
    (small : r < 1/4) (witness : ∃ t, p.ok t ∧ t.Small M p.τ)
    {i j : G} (hi : i ∈ U) (hj : j ∈ U) (diff : j ≠ i)
    (im : ¬p.Movable M D r i) (jm : ¬p.Movable M D r j) :
    ∃ u ∈ insert 0 D, p.Rule M D r i j u := by
  classical
  obtain ⟨t,ok,sm⟩ := witness
  have peak (x) (hx : x ∈ U) :
      ∃ z ∈ A, p.Fine M r (z-x) ∧ ∀ w ∈ A, p.Fine M r (w-x) →
        t.f (w-x) ≤ t.f (z-x) := by
    let S := A.filter fun z => p.Fine M r (z-x)
    obtain ⟨z,hz,c⟩ := st.real _ (st.sub hx)
    obtain ⟨w,hw,top⟩ := S.exists_max_image (fun w => t.f (w-x))
      ⟨z,mem_filter.mpr ⟨hz,c⟩⟩
    exact ⟨w,(mem_filter.mp hw).1,(mem_filter.mp hw).2,
      fun v hv he => top v (mem_filter.mpr ⟨hv,he⟩)⟩
  obtain ⟨a,ha,fa,ma⟩ := peak _ hi
  obtain ⟨b,hb,fb,mb⟩ := peak _ hj
  obtain ⟨z,hz,w,hw,sum,alt⟩ := nus.2 a ha b hb
  have pos := p.pos.trans st.room
  have loss := fa.add fb
  have old {z w v : G} (eq : a+b=z+w) (zo : p.Fine M (1/16) z)
      (wo : p.Fine M (1/16+r) (w-v)) : p.Rule M D r i j v := by
    left
    rw [show i+j-v=z+(w-v)-(a-i+(b-j)) by rw [←add_sub_assoc,←eq]; abel]
    exact ((zo.add wo).sub loss).mono Subset.rfl (by linarith)
  rcases st.covers z hz with zo|⟨u,hu,zu⟩ <;>
    rcases st.covers w hw with wo|⟨v,hv,wv⟩
  · exact ⟨0,mem_insert_self _ _,old sum zo (by rw [sub_zero]; exact wo.mono Subset.rfl (by linarith))⟩
  · exact ⟨v,mem_insert_of_mem hv,old sum zo (wv.mono Subset.rfl (by linarith))⟩
  · exact ⟨u,mem_insert_of_mem hu,old (sum.trans (add_comm _ _)) wo
      (zu.mono Subset.rfl (by linarith))⟩
  have ab : p.Fine M (4*r) (i+j-(u+v)) := by
    rw [show i+j-(u+v)=z-u+(w-v)-(a-i+(b-j)) by
      rw [sub_add_sub_comm,←sum]; abel]
    exact ((zu.add wv).sub loss).mono Subset.rfl (by linarith)
  have val {x y} (hx : x ∈ A) (hy : y ∈ A) (fx : p.Fine M r (x-i))
      (fy : p.Fine M r (y-j)) (e : a+b=x+y) : a=x ∧ b=y :=
    MergedHigh.maximal_offsets t.f t.inj t.four i j a b x y e
      ((fa t ok sm).trans_lt small) ((fb t ok sm).trans_lt small)
      ((fx t ok sm).trans_lt small) ((fy t ok sm).trans_lt small)
      (ma x hx fx) (mb y hy fy)
  have vi : v ≠ i := by
    intro e
    subst v
    rw [show i+j-(u+i)=j-u by abel] at ab
    by_cases eq : u=j
    · subst u
      have e := val hw hz wv zu (sum.trans (add_comm _ _))
      exact alt (Or.inr e)
    exact jm (Or.inr ⟨u,hu,eq,ab.mono Subset.rfl (by linarith)⟩)
  have vj : v ≠ j := by
    intro e
    subst v
    rw [show i+j-(u+j)=i-u by abel] at ab
    by_cases eq : u=i
    · subst u
      exact alt (Or.inl (val hz hw zu wv sum))
    exact im (Or.inr ⟨u,hu,eq,ab.mono Subset.rfl (by linarith)⟩)
  exact ⟨u,mem_insert_of_mem hu,Or.inr ⟨v,hv,vi,vj,ab⟩⟩

end Regime
#print axioms Regime.State.rule

namespace Regime
variable {p : Regime G} {A M N D U : Finset G} {r : ℝ}

theorem State.hits (st : p.State A M D U r) (nus : NoUniqueSums A)
    (small : r < 1/4) (witness : ∃ t, p.ok t ∧ t.Small M p.τ)
    {m : ℕ} (mp : 0 < m) (cap : D.card+1 ≤ m^2) (big : 8 ≤ U.card) :
    ∃ N T : Finset G, M ⊆ N ∧ N.card ≤ M.card+5*m ∧ T ⊆ U ∧
        U.card ≤ 8*T.card ∧ ∀ x ∈ T, p.Movable N D r x := by
  classical
  let T := U.filter (p.Movable M D r)
  by_cases many : U.card ≤ 8*T.card
  · exact ⟨M,T,Subset.rfl,by omega,filter_subset _ _,many,fun _ h => (mem_filter.mp h).2⟩
  let S := U \ T
  have su : S ⊆ U := sdiff_subset
  have size : S.card + T.card = U.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have fixed (x) (h : x ∈ S) : ¬p.Movable M D r x :=
    fun e => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨su h,e⟩)
  have all : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → ∃ u ∈ insert 0 D, p.Rule M D r i j u :=
    fun i hi j hj ne => st.rule nus small witness (su hi) (su hj) ne (fixed i hi) (fixed j hj)
  choose! f hf hr using all
  let hit := fun B => S.filter (p.Movable (M ∪ B) D r)
  obtain ⟨B,cost,served⟩ := Greedy.joint S (insert 0 D) f hit m mp (by omega)
    ((card_insert_le _ _).trans cap) hf
    (fun i hi j hj ne B a b => mem_filter.mpr ⟨hi,(hr i hi j hj ne).fire st.room
      subset_union_left (mem_union_right _ a) (mem_union_right _ b)⟩)
    (fun i hi j hj ne B a b => mem_filter.mpr ⟨hj,(hr i hi j hj ne).rev.fire st.room
      subset_union_left (mem_union_right _ a) (mem_union_right _ b)⟩)
  exact ⟨M ∪ B,hit B,subset_union_left,(card_union_le _ _).trans (by omega),
    (filter_subset _ _).trans su, by omega,fun _ h => (mem_filter.mp h).2⟩

theorem State.step (st : p.State A M D U r) (nus : NoUniqueSums A)
    (small : r < 1/4) (witness : ∃ t, p.ok t ∧ t.Small M p.τ)
    {m : ℕ} (mp : 0 < m) (cap : D.card+1 ≤ m^2) (big : 8 ≤ U.card) :
    ∃ N D' U' : Finset G, N.card ≤ M.card+5*m ∧ D'.card ≤ D.card ∧
        24*U'.card ≤ 23*U.card ∧ p.State A N D' U' (8*r) := by
  classical
  obtain ⟨N,T,sub,cost,tu,many,h⟩ := st.hits nus small witness mp cap big
  have moves : ∀ x ∈ T, ∃ y : G, y ∈ D ∧
      (y=x → p.Fine N (1/8+7*r) x) ∧ (y≠x → p.Fine N (7*r) (x-y)) := by
    intro x hx
    rcases h x hx with a|⟨y,hy,b,c⟩
    · exact ⟨x,st.sub (tu hx), fun _ => a, fun e => (e rfl).elim⟩
    exact ⟨y,hy,fun e => (b e).elim,fun _ => c⟩
  choose! f hd hs he using moves
  obtain ⟨S,sT,lb,safe⟩ := Greedy.remove_many T f
  let D' := D.filter fun x => x ∉ S ∨ f x=x
  let U' := U \ S
  have du : D' ⊆ D := filter_subset _ _
  have su := sT.trans tu
  have eq : U'.card + S.card = U.card := card_sdiff_add_card_eq_card su
  have pos := p.pos.trans st.room
  refine ⟨N,D',U',cost,card_le_card du,by omega,?_,?_,?_,?_,by linarith [st.room]⟩
  · intro x hx
    exact mem_filter.mpr ⟨st.sub (mem_sdiff.mp hx).1,Or.inl (mem_sdiff.mp hx).2⟩
  · intro z hz
    rcases st.covers z hz with old|⟨d,hD,offset⟩
    · exact Or.inl (old.mono sub le_rfl)
    right
    by_cases keep : d ∈ D'
    · exact ⟨d,keep,offset.mono sub (by linarith)⟩
    obtain ⟨ins,ne⟩ : d ∈ S ∧ f d ≠ d := by
      simpa only [D',mem_filter,hD,true_and,not_or,not_not] using keep
    have stays := (safe d ins).resolve_left ne
    refine ⟨f d,mem_filter.mpr ⟨hd _ (sT ins),Or.inl stays⟩,?_⟩
    rw [← sub_add_sub_cancel z d (f d)]
    exact ((offset.mono sub le_rfl).add (he d (sT ins) ne)).mono Subset.rfl (by linarith)
  · intro d hd
    obtain ⟨z,hz,hz'⟩ := st.real d (du hd)
    exact ⟨z,hz,hz'.mono sub (by linarith)⟩
  · intro x hx parked
    by_cases hU : x ∈ U
    · have ins : x ∈ S := by
        by_contra n
        exact parked (mem_sdiff.mpr ⟨hU,n⟩)
      have stay := (mem_filter.mp hx).2.resolve_left (not_not.mpr ins)
      exact (hs x (sT ins) stay).mono Subset.rfl (by linarith)
    exact (st.parked x (du hx) hU).mono sub (by linarith)
end Regime
#print axioms Regime.State.step

theorem turn_contra (A : Finset G) (nus : NoUniqueSums A)
    (t : Turn G) (small : ∀ z ∈ A, |t.f z| < 1/4) : False := by
  obtain ⟨a,ha,top⟩ := A.exists_max_image t.f (nus_nonempty nus)
  obtain ⟨u,hu,v,hv,e,alt⟩ := nus.2 a ha a ha
  exact alt (Or.inl (MergedHigh.maximal_offsets t.f t.inj t.four 0 0 a a u v e
    (by simpa using small _ ha) (by simpa using small _ ha) (by simpa using small _ hu)
    (by simpa using small _ hv) (by simpa using top _ hu) (by simpa using top _ hv)))

namespace Regime
variable {p : Regime G} {A : Finset G}

theorem State.finishFew (nus : NoUniqueSums A)
    {M D U : Finset G} {r : ℝ} (st : p.State A M D U r)
    (small : r < 1/32) (h0 : U.card < 8)
    (tests : ∀ N : Finset G, N.card ≤ M.card + 8 →
      ∃ t, p.ok t ∧ t.Small N p.τ) : False := by
  have pos := p.pos.trans st.room
  obtain ⟨t,ok,sm⟩ := tests (M ∪ U) ((card_union_le _ _).trans (by omega))
  have onM : t.Small M p.τ := fun f hf => sm _ (mem_union_left _ hf)
  apply turn_contra A nus t
  intro z hz
  rcases st.covers _ hz with a|⟨d,hd,hz'⟩
  · linarith [a t ok onM]
  have b : |t.f d| ≤ 1/8+r := by
    by_cases hu : d ∈ U
    · linarith [sm _ (mem_union_right _ hu),st.room]
    exact st.parked _ hd hu t ok onM
  have e := t.tri (p.bounded t ok) (z-d) d
  rw [sub_add_cancel] at e
  linarith [hz' t ok onM]

theorem State.finish (nus : NoUniqueSums A) {m : ℕ} (mp : 0 < m)
    (h : ℕ) {M D U : Finset G} {r : ℝ} (st : p.State A M D U r)
    (cap : D.card+1 ≤ m^2) (limit : U.card*23^h < 8*24^h)
    (radius : r*8^h < 1/32)
    (tests : ∀ N : Finset G, N.card ≤ M.card + h*(5*m)+8 →
      ∃ t, p.ok t ∧ t.Small N p.τ) : False := by
  induction h generalizing M D U r with
  | zero =>
    simp only [pow_zero,mul_one,zero_mul,add_zero] at *
    exact st.finishFew nus radius limit tests
  | succ j ih =>
    have pos := p.pos.trans st.room
    have small : r < 1/32 := by
      apply lt_of_le_of_lt _ radius
      exact le_mul_of_one_le_right pos (one_le_pow₀ (by norm_num))
    by_cases h0 : U.card < 8
    · exact st.finishFew nus small h0 (fun N h => tests N (by omega))
    obtain ⟨N,D',U',cost,dec,reduc,new⟩ :=
      st.step nus (by linarith) (tests M (by omega)) mp cap (by omega)
    apply ih new (by omega)
    · rw [pow_succ,pow_succ] at limit
      have e := Nat.mul_le_mul_right (23^j) reduc
      suffices h : 24*(U'.card*23^j) < 24*(8*24^j) by omega
      nlinarith
    · rw [pow_succ] at radius
      nlinarith
    · intro N' hN'
      apply tests
      rw [Nat.succ_mul]
      omega

end Regime
#print axioms Regime.State.finish

theorem tail_finish {A F H R : Finset G} (nus : NoUniqueSums A)
    {ε τ : ℝ} (ht : 0 ≤ τ) (he : 5*ε ≤ 1/16)
    (cover : TailCover A F H R ε τ) (h m : ℕ) (mp : 0 < m)
    (cap : R.card + 1 ≤ m^2) (steps : R.card*23^h < 8*24^h)
    (radius : 103*τ*8^h < 1/32)
    (tests : ∀ M : Finset G, M.card ≤ h*(5*m)+8 →
      ∃ t : Turn G, t.Bounded ∧ t.Small F τ ∧ t.Small H ε ∧ t.Small M τ) : False := by
  classical
  let p : Regime G := ⟨fun t => t.Bounded ∧ t.Small F τ ∧ t.Small H ε,
    fun _ a => a.1,τ,ht⟩
  let D := R.filter fun x => ∃ z ∈ A, p.Fine ∅ (103*τ) (z-x)
  have state : p.State A ∅ D D (103*τ) := by
    refine ⟨Subset.rfl,?_,fun _ hd => (mem_filter.mp hd).2,fun _ e n => (n e).elim,?_⟩
    · intro z hz
      rcases cover z hz with old|⟨r,hr,small⟩
      · exact Or.inl (fun t ok _ => (old t ok.1 ok.2.1 ok.2.2).trans he)
      have cost : p.Fine ∅ (103*τ) (z-r) := fun t ok _ => small _ ok.1 ok.2.1 ok.2.2
      exact Or.inr ⟨r,mem_filter.mpr ⟨hr,z,hz,cost⟩,cost⟩
    · change τ ≤ 103*τ; linarith
  have dd : D.card ≤ R.card := card_filter_le _ _
  refine state.finish nus mp h (by omega)
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ dd) steps) radius ?_
  intro M bound
  obtain ⟨t,std,hf,hh,hm⟩ := tests M (by simpa using bound)
  exact ⟨t,⟨std,hf,hh⟩,hm⟩

#print axioms tail_finish

end Green27.Sparse
