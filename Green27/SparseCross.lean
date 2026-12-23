import Green27.SparsePieces

namespace Green27.Sparse
open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

namespace Chart
variable (d : Chart G)

/-- Two actual points forming another pair with the same sum. -/
def Alt (a b u v : G) := u ∈ d.A ∧ v ∈ d.A ∧ a+b=u+v ∧ ¬ SamePair a b u v

theorem alternative {a b : G} (ha : a ∈ d.A) (hb : b ∈ d.A) :
    ∃ u v, d.Alt a b u v := by
  obtain ⟨u,hu,v,hv,e,h⟩ := d.nus.2 _ ha _ hb
  exact ⟨u,v,hu,hv,e,h⟩

def Eligible (x y : G) := fun z => d.At z x y

theorem select_max (t : Turn G) {x h : G} (e : (x,h) ∈ d.E) :
    ∃ a, d.At a x h ∧ ∀ u, d.At u x h → t.f (u-(x+h)) ≤ t.f (a-(x+h)) := by
  classical
  obtain ⟨z,hz⟩ := d.edgeAt e
  obtain ⟨a,ha,m⟩ := (d.A.filter (d.Eligible x h)).exists_max_image
    (fun u => t.f (u-(x+h))) ⟨z,mem_filter.mpr ⟨hz.1,hz⟩⟩
  exact ⟨a,(mem_filter.mp ha).2,fun u hu => m u (mem_filter.mpr ⟨hu.1,hu⟩)⟩

theorem split_four {x h y k a b : G}
    (sp : d.Split)
    (ex : (x,h) ∈ d.E) (ey : (y,k) ∈ d.E)
    (ha : d.At a x h) (hb : d.At b y k)
    (xy : y ∉ d.N x) (xk : k ∉ d.N x) (hy : y ∉ d.N h) (hk : k ∉ d.N h) :
    ∃ u v, d.Alt a b u v ∧
       ((d.At u x h ∧ d.At v y k) ∨ (d.At u x y ∧ d.At v h k) ∨
          (d.At u x k ∧ d.At v h y)) := by
  obtain ⟨s,t,hs,ht,he,hd⟩ := d.alternative ha.1 hb.1
  obtain ⟨p⟩ := sp a b x h y k s t ex ey ha hb hs ht he hd
  have xh : h ∉ d.N x := fun h' => d.far₂ ex (d.sub₂ _ h')
  have yk : k ∉ d.N y := fun h' => d.far₂ ey (d.sub₂ _ h')
  have rev (r s : G) (h : s ∉ d.N r) : r ∉ d.N s := fun e => h (d.sym e)
  have sep : ∀ i j : Slot, j ≠ i → ![x,h,y,k] j ∉ d.N (![x,h,y,k] i) := by
    intro i j ne
    fin_cases i <;> fin_cases j <;>
      first | exact (ne rfl).elim | exact xh | exact xy | exact xk | exact hy | exact hk | exact yk | exact rev _ _ xh | exact rev _ _ xy | exact rev _ _ xk | exact rev _ _ hy | exact rev _ _ hk | exact rev _ _ yk
  obtain ⟨f,inj,hit⟩ := p.all_separate sep
  have oriented (i j : Slot) (e : mate4 (f i) = f j) :
      d.At (output s t (f i)) (![x,h,y,k] i) (![x,h,y,k] j) := by
    have g := d.atSlot hs ht (f i)
    rw [e, hit i, hit j] at g
    exact g
  have alt (j : Slot) (h1 : j ≠ 0) (h2 : mate4 (f 0) ≠ f j) :
      d.Alt a b (output s t (f 0)) (output s t (f j)) :=
    ⟨(d.atSlot hs ht (f 0)).1, (d.atSlot hs ht (f j)).1,
       out_pair he hd _ _ (inj.ne h1.symm) h2⟩
  rcases pair_options f inj with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩
  · exact ⟨_,_,alt 2 (by decide) (by rw [l]; exact inj.ne (by decide)),
      Or.inl ⟨oriented 0 1 l,oriented 2 3 r⟩⟩
  · exact ⟨_,_,alt 1 (by decide) (by rw [l]; exact inj.ne (by decide)),
      Or.inr (Or.inl ⟨oriented 0 2 l,oriented 1 3 r⟩)⟩
  · exact ⟨_,_,alt 1 (by decide) (by rw [l]; exact inj.ne (by decide)),
      Or.inr (Or.inr ⟨oriented 0 3 l,oriented 1 2 r⟩)⟩

theorem crossing (sp : d.Split) (t : Turn G)
    (small : ∀ z ∈ d.F, |t.f z| < 1/4) : d.Crosses := by
  intro x h y k ex ey xy hy xk hk
  obtain ⟨a,ha,ma⟩ := d.select_max t ex
  obtain ⟨b,hb,mb⟩ := d.select_max t ey
  have red (i j : G) (ne : j ∉ d.N₂ i) : j ∉ d.N i := fun e => ne (d.sub₂ _ e)
  obtain ⟨u,v,hAlt,types⟩ := d.split_four sp ex ey ha hb
    (red _ _ xy) (red _ _ xk) (red _ _ hy) (red _ _ hk)
  rcases types with ⟨hu,hv⟩|⟨hu,hv⟩|⟨hu,hv⟩
  · have orig := MergedHigh.maximal_offsets t.f t.inj t.four (x+h) (y+k)
      a b u v hAlt.2.2.1 (small _ ha.error) (small _ hb.error)
      (small _ hu.error) (small _ hv.error) (ma _ hu) (mb _ hv)
    exact (hAlt.2.2.2 (Or.inl orig)).elim
  · exact Or.inl ⟨hu.edge (d.vert ex) (d.vert ey) xy,
      hv.edge (d.vert (d.rev ex)) (d.vert (d.rev ey)) hk⟩
  · exact Or.inr ⟨hu.edge (d.vert ex) (d.vert (d.rev ey)) xk,
      hv.edge (d.vert (d.rev ex)) (d.vert ey) hy⟩

end Chart
#print axioms Chart.crossing

namespace Turn
variable (t : Turn G)
def Bounded : Prop := ∀ x, |t.f x| ≤ 1/2
theorem minus (h : t.Bounded) : t.neg.Bounded :=
  fun x => by simpa [neg] using h x

theorem small_sub (std : t.Bounded) {u v : G} {τ : ℝ}
    (hv : |t.f v| ≤ 1/100) (tiny : τ ≤ 1/100)
    (e : |t.f (u-v)| ≤ τ) : |t.f u - t.f v| ≤ τ := by
  obtain ⟨z,he⟩ := t.add (u-v) v
  rw [sub_add_cancel] at he
  obtain ⟨a,b⟩ := abs_le.mp (std u)
  obtain ⟨c,d⟩ := abs_le.mp hv
  obtain ⟨f,g⟩ := abs_le.mp e
  have lo : (-1:ℝ) < (z:ℝ) := by linarith
  have hi : (z:ℝ) < 1 := by linarith
  have l' : (-1:ℤ) < z := by exact_mod_cast lo
  have h' : z < (1:ℤ) := by exact_mod_cast hi
  rw [show z=0 by omega, Int.cast_zero] at he
  rw [show t.f u - t.f v = t.f (u-v) by linarith]
  exact e

end Turn

namespace Chart
variable (d : Chart G)

structure Star (d : Chart G) (t : Turn G) (x h a : G) : Prop where
  xlow : ¬ d.High x
  unpaid : ¬d.Paid x
  edge : (x,h) ∈ d.E
  point : d.At a x h
  top : ∀ z w, (x,w) ∈ d.E → d.At z x w → t.f (z-x) ≤ t.f (a-x)

def Test (d : Chart G) (t : Turn G) (τ : ℝ) : Prop :=
  t.Bounded ∧ (∀ f ∈ d.F, |t.f f| ≤ τ) ∧ (∀ h ∈ d.highs, |t.f h| ≤ 1/100)

def Covers (d : Chart G) : Prop := ∀ {x y}, (x,y) ∈ d.E → d.High x ∨ d.High y

theorem star_offset {t : Turn G} {τ : ℝ} (test : d.Test t τ) (tiny : τ ≤ 1/100)
    (cv : d.Covers) {x h z : G} (low : ¬d.High x)
    (e : (x,h) ∈ d.E) (mem : d.At z x h) :
    |t.f (z-x) - t.f h| ≤ τ ∧ |t.f (z-x)| < 1/4 := by
  have small := test.2.2 h ((d.high_iff (d.vert (d.rev e))).mpr ((cv e).resolve_left low))
  have diff := t.small_sub test.1 (u:=z-x) small tiny
    (by rw [sub_sub]; exact test.2.1 _ mem.error)
  refine ⟨diff,?_⟩
  obtain ⟨l,u⟩ := abs_le.mp small
  obtain ⟨l',u'⟩ := abs_le.mp diff
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem choose_star (t : Turn G) {x h₀ : G} (low : ¬d.High x) (unpaid : ¬d.Paid x)
    (e : (x,h₀) ∈ d.E) : ∃ h a, d.Star t x h a := by
  classical
  let S := d.A.filter fun z => ∃ h, (x,h) ∈ d.E ∧ d.At z x h
  obtain ⟨z,hz⟩ := d.edgeAt e
  have ne : S.Nonempty := ⟨z,mem_filter.mpr ⟨hz.1,h₀,e,hz⟩⟩
  obtain ⟨a,ha,top⟩ := S.exists_max_image (fun z => t.f (z-x)) ne
  obtain ⟨_,h,he,hpt⟩ := mem_filter.mp ha
  exact ⟨h,a,low,unpaid,he,hpt,fun z w e m => top z (mem_filter.mpr ⟨m.1,w,e,m⟩)⟩

theorem star_large {t : Turn G} {τ : ℝ} (test : d.Test t τ) (tiny : τ ≤ 1/100)
    (cv : d.Covers) {x h a h₀ : G} (s : d.Star t x h a) (e : (x,h₀) ∈ d.E) :
    t.f h₀ - 2*τ ≤ t.f h := by
  obtain ⟨z,hz⟩ := d.edgeAt e
  have g := (abs_le.mp (d.star_offset test tiny cv s.xlow e hz).1).1
  have k := (abs_le.mp (d.star_offset test tiny cv s.xlow s.edge s.point).1).2
  linarith [s.top z h₀ e hz]

end Chart

namespace Pieces
variable {d : Chart G} {q v : Slot → G} (s : Pieces d q v)

theorem only_input (i : Slot) (h : ∀ j, s.pin i = s.pin j → j = i) :
    d.Alone v (q i) (s.part i) := by
  have hs : block s.pin (s.pin i) = {i} := by
    ext j
    rw [inblock,mem_singleton]
    exact ⟨fun e => h j e.symm,fun e => by rw [e]⟩
  exact ⟨s.not_single i hs,fun j hj => s.touches i j (inblock.mp hj).symm,
    fun j => s.identify i j hs,by simpa only [hs,sum_singleton] using s.balance (s.pin i)⟩

end Pieces
#print axioms Chart.star_large

namespace Pieces
variable {d : Chart G} {x h y k : G} {v : Slot → G}
    (s : Pieces d ![x,h,y,k] v)

/-- Both separated and merged high pieces give a single high output set.
No condition about the relative distance between h and k is used. -/
theorem combine (a0 : ∀ j, s.pin 0 = s.pin j → j = 0)
    (a2 : ∀ j, s.pin 2 = s.pin j → j = 2) :
    ∃ H : Finset Slot, Disjoint (s.part 0) H ∧ Disjoint (s.part 2) H ∧
      h+k-(∑ i ∈ H, v i) ∈ d.F ∧
      ∀ i ∈ H, v i ∈ d.C →
        ((v i = h ∨ v i = k) ∧ (s.part 0).card=1 ∧ (s.part 2).card=1) ∨
          (v i ∈ d.N h ∧ v i ∈ d.N k) := by
  have a01 : s.pin 0 ≠ s.pin 1 := fun e => (by decide : (1:Slot)≠0) (a0 1 e)
  have a03 : s.pin 0 ≠ s.pin 3 := fun e => (by decide : (3:Slot)≠0) (a0 3 e)
  have a21 : s.pin 2 ≠ s.pin 1 := fun e => (by decide : (1:Slot)≠2) (a2 1 e)
  have a23 : s.pin 2 ≠ s.pin 3 := fun e => (by decide : (3:Slot)≠2) (a2 3 e)
  by_cases hk : s.pin 1 = s.pin 3
  · have pair : block s.pin (s.pin 1) = {1,3} := by
      ext i
      rw [inblock,mem_insert,mem_singleton]
      fin_cases i <;> simp_all
    refine ⟨s.part 1, block_disjoint a01, block_disjoint a21, ?_, ?_⟩
    · have bal := s.balance (s.pin 1)
      rw [pair,sum_pair (by decide : (1:Slot)≠3)] at bal
      exact bal
    · intro i hi hv
      have hp := inblock.mp hi
      exact Or.inr ⟨s.touches 1 i hp.symm hv,
        s.touches 3 i (hk.symm.trans hp.symm) hv⟩
  · have a1 := s.only_input 1 (by
      intro j e
      fin_cases j
      · exact (a01 e.symm).elim
      · rfl
      · exact (a21 e.symm).elim
      · exact (hk e).elim)
    have a3 := s.only_input 3 (by
      intro j e
      fin_cases j
      · exact (a03 e.symm).elim
      · exact (hk e.symm).elim
      · exact (a23 e.symm).elim
      · rfl)
    have a02 : s.pin 0 ≠ s.pin 2 := fun e => (by decide : (2:Slot)≠0) (a0 2 e)
    have union : Disjoint (s.part 0 ∪ s.part 2) (s.part 1 ∪ s.part 3) :=
      disjoint_union_left.mpr
        ⟨disjoint_union_right.mpr ⟨block_disjoint a01,block_disjoint a03⟩,
         disjoint_union_right.mpr ⟨block_disjoint a21,block_disjoint a23⟩⟩
    have ub := card_le_univ ((s.part 0 ∪ s.part 2) ∪ (s.part 1 ∪ s.part 3))
    rw [card_union_of_disjoint union,card_union_of_disjoint (block_disjoint a02),
      card_union_of_disjoint (block_disjoint hk),show Fintype.card Slot = 4 by decide] at ub
    change (s.part 0).card + (s.part 2).card + ((s.part 1).card + (s.part 3).card) ≤ 4 at ub
    have n0 := card_pos.mpr (s.only_input 0 a0).ne
    have n2 := card_pos.mpr (s.only_input 2 a2).ne
    have n1 := card_pos.mpr a1.ne
    have n3 := card_pos.mpr a3.ne
    obtain ⟨i,hi⟩ := card_eq_one.mp (show (s.part 1).card=1 by omega)
    obtain ⟨j,hj⟩ := card_eq_one.mp (show (s.part 3).card=1 by omega)
    have diff : i ≠ j := by
      have hd : Disjoint (s.part 1) (s.part 3) := block_disjoint hk
      simpa [hi,hj] using hd
    have vi : v i = h := a1.matchOne i hi
    have vj : v j = k := a3.matchOne j hj
    refine ⟨s.part 1 ∪ s.part 3,(disjoint_union_left.mp union).1,
      (disjoint_union_left.mp union).2,?_,?_⟩
    · simpa [hi,hj,diff,vi,vj] using d.zero
    · intro z hz _
      simp only [hi,hj,mem_union,mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Or.inl ⟨Or.inl vi,by omega,by omega⟩
      · exact Or.inl ⟨Or.inr vj,by omega,by omega⟩

end Pieces
#print axioms Pieces.combine

end Green27.Sparse
