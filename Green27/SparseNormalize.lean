import Green27.SparseClasses

namespace Green27.Sparse
open Finset

open scoped Classical
variable {G V : Type*} [AddCommGroup G] [DecidableEq G] [Fintype V] [DecidableEq V]

noncomputable def scaled [Fintype G] (S : Finset G) (k : ℝ) :=
  univ.filter fun z => ∀ t : Turn G, t.Bounded → ∀ δ : ℝ, 0 ≤ δ →
    t.Small S δ → |t.f z| ≤ k*δ

theorem in_scaled [Fintype G] {S : Finset G} {k : ℝ} {z : G} :
    z ∈ scaled S k ↔ ∀ t : Turn G, t.Bounded → ∀ δ : ℝ, 0 ≤ δ →
      t.Small S δ → |t.f z| ≤ k*δ := by simp [scaled]
theorem scaled_zero [Fintype G] (S : Finset G) {k : ℝ} (pos : 0 ≤ k) :
    0 ∈ scaled S k := by
  apply in_scaled.mpr
  intro t _ δ h _
  simp only [t.zero,abs_zero]
  exact mul_nonneg pos h

abbrev Eight := Slot ⊕ Slot

def signed (f : V → G) (i : Eight) (x : V) : G :=
  Sum.elim (fun _ => f x) (fun _ => -f x) i

theorem mass_formula (f : V → G) (q v : Slot → V) (pin pout : Slot → ℕ) (k : ℕ) :
    Split.mass (Sum.elim q v) (signed f)
        (univ.filter fun i : Eight => Sum.elim pin pout i = k) =
    (∑ i ∈ block pin k, f (q i)) - ∑ i ∈ block pout k, f (v i) := by
  unfold Split.mass block
  rw [sum_filter,Fintype.sum_sum_type,sum_filter,sum_filter,sub_eq_add_neg,← sum_neg_distrib]
  simp [signed,apply_ite]

theorem mass_all (f : V → G) (q v : Slot → V) :
    Split.mass (Sum.elim q v) (signed f) univ =
    (f (q 0)+f (q 1)+f (q 2)+f (q 3)) - (f (v 0)+f (v 1)+f (v 2)+f (v 3)) := by
  unfold Split.mass
  rw [Fintype.sum_sum_type,Fin.sum_univ_four,Fin.sum_univ_four]
  simp only [signed,Sum.elim_inl,Sum.elim_inr]
  abel

theorem mass_change (t : Turn G) (std : t.Bounded) {f g : V → G}
    {δ : ℝ} (hn : 0 ≤ δ) (cheap : ∀ a, |t.f (f a - g a)| ≤ δ)
    (w : Eight → V) (R : Finset Eight) :
    |t.f (Split.mass w (signed g) R)| ≤ |t.f (Split.mass w (signed f) R)| + 8*δ := by
  have each (i : Eight) : |t.f (signed g i (w i) - signed f i (w i))| ≤ δ := by
    cases i with
    | inl j =>
      change |t.f (g _-f _)| ≤ δ
      rw [← neg_sub]
      exact (t.neg_le std _).trans (cheap _)
    | inr j =>
      simp only [signed,Sum.elim_inr,neg_sub_neg]
      exact cheap _
  have dif : |t.f (Split.mass w (signed g) R - Split.mass w (signed f) R)| ≤ 8*δ := by
    unfold Split.mass
    rw [← sum_sub_distrib]
    refine (t.triangle_sum std _ _).trans ((sum_le_sum (g:=fun _ => δ) (fun i _ => each i)).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    have n : (R.card:ℝ) ≤ 8 := by
      exact_mod_cast (card_le_univ R).trans_eq (show Fintype.card Eight=8 by decide)
    exact mul_le_mul_of_nonneg_right n hn
  have h := t.tri std (Split.mass w (signed g) R - Split.mass w (signed f) R)
      (Split.mass w (signed f) R)
  rw [sub_add_cancel] at h
  linarith

structure Raw (G V : Type*) [AddCommGroup G] [DecidableEq G] where
  A : Finset G
  nus : NoUniqueSums A
  f : V → G
  injective : Function.Injective f
  l : G → V
  r : G → V
  F : Finset G
  err : ∀ x ∈ A, x-(f (l x)+f (r x)) ∈ F

/-- Data of the projected alphabet before the graph argument. -/
structure Projection (G V : Type*) [AddCommGroup G] [DecidableEq G] [Fintype V] [DecidableEq V] extends Raw G V where
  g : V → G
  N : V → Finset V
  refl : ∀ x, x ∈ N x
  sym : ∀ x y, y ∈ N x → x ∈ N y
  cost : Finset G
  zero : 0 ∈ cost
  per : ∀ x ∈ A, x-(g (l x)+g (r x)) ∈ cost

namespace Projection
variable (p : Projection G V)

def live := (univ.image p.g).erase 0
def cover (x : G) := (univ.filter fun a => p.g a=x).biUnion
  (fun a => ((p.N a).image p.g).erase 0)
theorem seen (a : V) : p.g a = 0 ∨ p.g a ∈ p.live := by
  by_cases h : p.g a=0
  · exact Or.inl h
  · exact Or.inr (mem_erase.mpr ⟨h,mem_image_of_mem _ (mem_univ _)⟩)
theorem mem_cover {x y : G} :
    y ∈ p.cover x ↔ y ≠ 0 ∧ ∃ a b : V, p.g a = x ∧ p.g b = y ∧ b ∈ p.N a := by
  constructor
  · intro h
    obtain ⟨a,ha,hb⟩ := mem_biUnion.mp h
    obtain ⟨ne,hb'⟩ := mem_erase.mp hb
    obtain ⟨b,inside,rfl⟩ := mem_image.mp hb'
    exact ⟨ne,a,b,(mem_filter.mp ha).2,rfl,inside⟩
  · rintro ⟨ne,a,b,rfl,rfl,h⟩
    exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,rfl⟩,
      mem_erase.mpr ⟨ne,mem_image_of_mem _ h⟩⟩

def near (x : G) := if x = 0 then ∅ else p.cover x

theorem mem_near {x y : G} :
    y ∈ p.near x ↔ x ≠ 0 ∧ y ≠ 0 ∧ ∃ a b : V, p.g a = x ∧ p.g b = y ∧ b ∈ p.N a := by
  by_cases e : x=0
  · simp [near,e]
  · simp [near,e,p.mem_cover]

theorem reversible {x y : G} (h : y ∈ p.near x) : x ∈ p.near y := by
  obtain ⟨a,b,i,j,l,r,c⟩ := p.mem_near.mp h
  exact p.mem_near.mpr ⟨b,a,j,i,r,l,p.sym _ _ c⟩

theorem touch {a b : V} (x : p.g a ≠ 0) (y : p.g b ≠ 0)
    (h : b ∈ p.N a) : p.g b ∈ p.near (p.g a) :=
  p.mem_near.mpr ⟨x,y,a,b,rfl,rfl,h⟩

theorem degree {k D : ℕ} (bd : ∀ x, (p.N x).card ≤ D)
    (fibre : ∀ x : G, x ≠ 0 → (univ.filter fun i => p.g i=x).card ≤ k)
    (x : G) : (p.near x).card ≤ k*D := by
  by_cases h : x = 0
  · simp [near,h]
  rw [near,if_neg h]
  apply le_trans (card_biUnion_le_card_mul _ _ D _)
  · exact Nat.mul_le_mul_right _ (fibre x h)
  · intro a _
    exact (card_erase_le).trans (card_image_le.trans (bd a))

end Projection

namespace Projection
variable (p : Projection G V)

noncomputable def relation := (p.live ×ˢ p.live).filter fun e =>
  e.2 ∉ (p.near e.1).biUnion p.near ∧
  ∃ z ∈ p.A, SamePair e.1 e.2 (p.g (p.l z)) (p.g (p.r z))

theorem in_relation {x y : G} : (x,y) ∈ p.relation ↔
    x ∈ p.live ∧ y ∈ p.live ∧ y ∉ (p.near x).biUnion p.near ∧
      ∃ z ∈ p.A, SamePair x y (p.g (p.l z)) (p.g (p.r z)) := by
  simp only [relation,mem_filter,mem_product,and_assoc]

noncomputable def chart : Chart G where
  C := p.live
  N := p.near
  withinC := by
    intro x y e
    obtain ⟨_,b,i,j,_,rfl,_⟩ := p.mem_near.mp e
    exact (p.seen _).resolve_left b
  self := by
    intro x e
    obtain ⟨ne,h⟩ := mem_erase.mp e
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact p.touch ne ne (p.refl _)
  sym := p.reversible
  E := p.relation
  vert := fun e => (p.in_relation.mp e).1
  rev := by
    intro x y e
    obtain ⟨hx,hy,far,z,hz,rel⟩ := p.in_relation.mp e
    refine p.in_relation.mpr ⟨hy,hx,?_,z,hz,?_⟩
    · intro e'
      obtain ⟨v,hv,a⟩ := mem_biUnion.mp e'
      exact far (mem_biUnion.mpr ⟨_,p.reversible a,p.reversible hv⟩)
    · rcases rel with h|h
      · exact Or.inr h.symm
      · exact Or.inl h.symm
  far := by
    intro x y e z a b
    exact (p.in_relation.mp e).2.2.1 (mem_biUnion.mpr ⟨z,a,p.reversible b⟩)
  A := p.A
  nus := p.nus
  nozero := notMem_erase _ _
  l x := p.g (p.l x)
  r x := p.g (p.r x)
  labels := fun x _ => ⟨p.seen _,p.seen _⟩
  F := p.cost
  zero := p.zero
  err := p.per
  realize := fun _ _ => p.in_relation

theorem orient {a x y : G} (h : p.chart.At a x y) {F : Finset G}
    (err : a-(p.f (p.l a)+p.f (p.r a)) ∈ F) :
    ∃ i j, p.g i=x ∧ p.g j=y ∧ a-(p.f i+p.f j) ∈ F := by
  rcases h with ⟨_,e|e⟩
  · exact ⟨_,_,e.1.symm,e.2.symm,err⟩
  · exact ⟨_,_,e.1.symm,e.2.symm,by rw [add_comm]; exact err⟩

theorem code_to_pieces (q v : Slot → V) (e : ∀ i, p.g (q i) ≠ 0)
    (code : Eight → ℕ)
    (decomp : ∀ k, Split.Good (signed p.f) p.N p.F (Sum.elim q v)
          (univ.filter (fun i => code i = k)))
    (one : ∀ x, p.f x ∈ p.F → p.g x = 0)
    (two : ∀ x y, p.f x - p.f y ∈ p.F → p.g x = p.g y)
    (price : ∀ k, Split.mass (Sum.elim q v) (signed p.g)
          (univ.filter (fun i => code i = k)) ∈ p.cost) :
    Nonempty (Pieces p.chart (p.g ∘ q) (p.g ∘ v)) := by
  let l := fun a => code (.inl a)
  let r := fun a => code (.inr a)
  have id : code = Sum.elim l r := by funext x; cases x <;> rfl
  have bal (k) : (∑ i ∈ block l k, p.f (q i)) - (∑ j ∈ block r k, p.f (v j)) ∈ p.F := by
    have u := (decomp k).1
    rw [id, mass_formula] at u
    exact u
  refine ⟨⟨l,r,?_,?_,?_,?_,?_⟩⟩
  · intro i j eq
    exact p.touch (e i) (e j) ((decomp (l i)).2 (.inl i)
      (mem_filter.mpr ⟨mem_univ _,rfl⟩) (.inl j) (mem_filter.mpr ⟨mem_univ _,eq.symm⟩))
  · intro i j eq hv
    exact p.touch (e i) (mem_erase.mp hv).1 ((decomp (l i)).2 (.inl i)
      (mem_filter.mpr ⟨mem_univ _,rfl⟩) (.inr j) (mem_filter.mpr ⟨mem_univ _,eq.symm⟩))
  · intro k
    have h := price k
    rw [id, mass_formula] at h
    exact h
  · intro i hi
    by_contra h
    apply e i
    apply one
    simpa [hi,not_nonempty_iff_eq_empty.mp h] using bal (l i)
  · intro i j hi hj
    apply Eq.symm
    apply two
    simpa [hi,hj] using bal (l i)

end Projection
#print axioms Projection.code_to_pieces

namespace Projection
variable [Fintype G] (p : Projection G V)

theorem four_fine {a b u v a' b' u' v' : G} {F : Finset G}
    (ha : a-a' ∈ F) (hb : b-b' ∈ F) (hu : u-u' ∈ F) (hv : v-v' ∈ F)
    (sum : a+b=u+v) : a'+b'-(u'+v') ∈ scaled F 4 := by
  apply in_scaled.mpr
  intro t std δ _ sm
  rw [show a'+b'-(u'+v')=(u-u'+(v-v'))-(a-a'+(b-b')) by
    rw [sub_add_sub_comm,sub_add_sub_comm a,sum]; abel]
  have e₁ := t.tri std (u-u') (v-v')
  have e₂ := t.tri std (a-a') (b-b')
  apply le_trans (t.sub std _ _)
  linarith [sm _ ha,sm _ hb,sm _ hu,sm _ hv]

theorem splitting {F : Finset G}
    (err : ∀ z ∈ p.A, z-(p.f (p.l z)+p.f (p.r z)) ∈ F)
    (one : ∀ x, p.f x ∈ p.F → p.g x = 0)
    (two : ∀ x y, p.f x - p.f y ∈ p.F → p.g x = p.g y)
    (decomp : ∀ w : Eight → V, Split.mass w (signed p.f) univ ∈ scaled F 4 →
      Divides univ (Split.Good (signed p.f) p.N p.F w))
    (price : ∀ w : Eight → V, ∀ T, Split.mass w (signed p.f) T ∈ p.F →
        Split.mass w (signed p.g) T ∈ p.cost) :
    p.chart.Split := by
  intro a b x h y k u v ex ey ha hb hu hv he _
  obtain ⟨x',h',x1,h1,ea⟩ := p.orient ha (err _ ha.1)
  obtain ⟨y',k',y1,k1,eb⟩ := p.orient hb (err _ hb.1)
  let q : Slot → V := ![x',h',y',k']
  let w : Slot → V := ![p.l u,p.r u,p.l v,p.r v]
  have ok : Split.mass (Sum.elim q w) (signed p.f) univ ∈ scaled F 4 := by
    rw [mass_all,add_assoc (p.f (q 0)+p.f (q 1)),add_assoc (p.f (w 0)+p.f (w 1))]
    exact four_fine ea eb (err _ hu) (err _ hv) he
  obtain ⟨code,cuts⟩ := decomp _ ok
  have eq : p.g ∘ q = ![x,h,y,k] := by
    funext i; fin_cases i
    · exact x1
    · exact h1
    · exact y1
    · exact k1
  have live : ∀ i, p.g (q i) ≠ 0 := by
    intro i
    change (p.g ∘ q) i ≠ 0
    rw [eq]
    have ne {x} (h : x ∈ p.chart.C) : x ≠ 0 := fun e => p.chart.nozero (e ▸ h)
    fin_cases i
    · exact ne (p.chart.vert ex)
    · exact ne (p.chart.vert (p.chart.rev ex))
    · exact ne (p.chart.vert ey)
    · exact ne (p.chart.vert (p.chart.rev ey))
  have e : p.g ∘ w = p.chart.val u v := by funext i; fin_cases i <;> rfl
  rw [← eq,← e]
  exact p.code_to_pieces q w live code cuts one two (fun k => price _ _ (cuts k).1)

end Projection
#print axioms Projection.splitting

namespace Raw
variable [Fintype G] (u : Raw G V)

def height (k : ℕ) : ℝ := 4*10^8 + 8*((2*k+1:ℝ)*(4*10^8))
def degree (k r : ℕ) : ℕ := k*(1+8*Petal.dstep r)

theorem norm_chart {k q r : ℕ} (kq : q ≤ k)
    (pos : 0 < q) (rp : 1 ≤ r)
    (room : (Petal.complexity (Fintype.card V):ℝ)*q < Real.exp ((r:ℝ)/(q:ℝ)^8)) :
    ∃ (S : Finset G) (d : Chart G), q*S.card ≤ 9*Fintype.card V ∧
      d.A = u.A ∧ d.F = scaled (u.F ∪ S) (height k) ∧
      d.C.card ≤ Fintype.card V ∧ (∀ x, (d.N x).card ≤ degree k r) ∧ d.Split := by
  classical
  have fit (i : Eight) (v : V) (t : Turn G) (std : t.Bounded) :
      |t.f (signed u.f i v)| ≤ |t.f (u.f v)| := by
    cases i
    · exact le_rfl
    · exact t.neg_le std _
  have n : Fintype.card Eight = 8 := by decide
  obtain ⟨S,N,E,count,incl,bd,sym,pricing,cuts⟩ :=
    Split.split_all u.f (signed u.f) fit n pos rp room 8 _ (scaled_zero u.F (by norm_num : (0:ℝ) ≤ 4))
  obtain ⟨T,hT,control⟩ := Classify.tag_control u.f E k
  let g := Classify.tag u.f E k
  let D := (S ∪ T).image u.f
  let B := u.F ∪ D
  have bill : q*D.card ≤ 9*Fintype.card V := by
    refine (Nat.mul_le_mul_left _ (card_image_le.trans (card_union_le S T))).trans ?_
    rw [mul_add]
    linarith [le_trans (Nat.mul_le_mul_right T.card kq) hT]
  have old {t : Turn G} {δ : ℝ} (h : t.Small B δ) : t.Small u.F δ :=
    fun _ e => h _ (mem_union_left _ e)
  have estimate {t : Turn G} (std : t.Bounded) {δ : ℝ}
      (hn : 0 ≤ δ) (sm : t.Small B δ) :
      t.Small E (4*10^8*δ) ∧
      ∀ x, |t.f (u.f x-g x)| ≤ (2*k+1:ℝ)*(4*10^8*δ) := by
    have pay (v) (hv : v ∈ S ∪ T) : |t.f (u.f v)| ≤ δ :=
      sm _ (mem_union_right _ (mem_image_of_mem u.f hv))
    have sc : t.Small (scaled u.F 4) (4*δ) :=
      fun _ e => in_scaled.mp e t std δ hn (old sm)
    have bound := pricing t std (4*δ) (by positivity) sc
      (fun v hv => (pay v (mem_union_left _ hv)).trans (by linarith))
    rw [show (10:ℝ)^8 * (4*δ) = 4*10^8*δ by ring] at bound
    exact ⟨bound,control t std _ (by positivity) bound
      (fun v hv => (pay v (mem_union_right _ hv)).trans (by linarith))⟩
  have om (z) (hz : z ∈ u.A) : z-(u.f (u.l z)+u.f (u.r z)) ∈ E := by
    apply incl
    apply in_scaled.mpr
    intro t std δ h s
    exact (s _ (u.err z hz)).trans (by linarith)
  have newcost (z) (hz : z ∈ u.A) : z-(g (u.l z)+g (u.r z)) ∈ scaled B (height k) := by
    apply in_scaled.mpr
    intro t std δ hn sm
    let a := u.l z
    let b := u.r z
    obtain ⟨es,gs⟩ := estimate std hn sm
    have triangle := t.tri std (z-(u.f a+u.f b)) ((u.f a-g a)+(u.f b-g b))
    have triangle' := t.tri std (u.f a-g a) (u.f b-g b)
    rw [show z-(u.f a+u.f b)+ (u.f a-g a+(u.f b-g b)) = z-(g (u.l z)+g (u.r z)) by
      unfold a b; abel] at triangle
    have ho : |t.f (z-(u.f a+u.f b))| ≤ 4*10^8*δ := es _ (om _ hz)
    unfold height
    have hn' : 0 ≤ (2*k+1:ℝ)*(4*10^8*δ) := by positivity
    linarith only [gs a,gs b,ho,triangle,triangle',hn']
  let raw : Raw G V := {u with F:=E,err:=om}
  let p : Projection G V := ⟨raw,g,N,fun x => (bd x).1,sym,
    scaled B (height k),scaled_zero _ (by unfold height; positivity),newcost⟩
  refine ⟨D,p.chart,bill,rfl,rfl,card_erase_le.trans (card_image_le.trans (le_of_eq card_univ)),
    p.degree (fun x => (bd x).2) (fun _ hx => Classify.fibre u.f E u.injective k hx),?_⟩
  refine p.splitting (F:=u.F) u.err
    (fun _ e => Classify.killed u.f E k e)
    (fun _ _ e => Classify.tag_eq u.f E k e)
    (fun w e => cuts w univ (by rw [card_univ,n]) e) ?_
  intro w T' h
  apply in_scaled.mpr
  intro t std δ hn sm
  obtain ⟨es,gs⟩ := estimate std hn sm
  have a := mass_change t std (by positivity) gs w T'
  have b : |t.f (Split.mass w (signed u.f) T')| ≤ 4*10^8*δ := es _ h
  change |t.f (Split.mass w (signed g) T')| ≤ height k*δ
  unfold height
  linarith only [a,b]

end Raw
#print axioms Raw.norm_chart

/-- Finite version of the whole conversion in Section 3 up to the
completion lemma. The multiplier needed at the first test is displayed
as a disjunct, so we do not assume it exists. -/
theorem two_summand_reduce [Fintype G] (A C F : Finset G)
    (nus : NoUniqueSums A) (rep : ∀ x ∈ A, ∃ u ∈ C, ∃ v ∈ C, x-(u+v) ∈ F)
    {k q r : ℕ} (kq : q ≤ k) (pos : 0 < q) (rp : 1 ≤ r)
    (room : (Petal.complexity C.card:ℝ)*q < Real.exp ((r:ℝ)/(q:ℝ)^8))
    {ε τ : ℝ} (ht : 0 ≤ τ) (he : τ ≤ ε) (sm : ε ≤ 1/100) :
    ∃ S : Finset G, q*S.card ≤ 9*C.card ∧
      let B := scaled (F ∪ S) (Raw.height k)
      (¬∃ t : Turn G, t.Small B τ) ∨
      ∃ H R : Finset G, H.card^2 ≤ 16*A.card ∧
         R.card ≤ 12*C.card*((Raw.degree k r)^4+1)+1 ∧ TailCover A B H R ε τ := by
  classical
  have ex : ∀ x ∈ A, ∃ u v : C, x - (u.val+v.val) ∈ F := by
    intro x hx
    obtain ⟨u,hu,v,hv,e⟩ := rep x hx
    exact ⟨⟨u,hu⟩,⟨v,hv⟩,e⟩
  obtain ⟨x,hx⟩ := nus_nonempty nus
  obtain ⟨u,_,_⟩ := ex x hx
  letI : Nonempty C := ⟨u⟩
  choose! l z h using ex
  let a : Raw G C := ⟨A,nus,Subtype.val,Subtype.val_injective,l,z,F,h⟩
  obtain ⟨S,d,bill,hA,hF,size,degree,split⟩ :=
    a.norm_chart kq pos rp (by simpa using room)
  refine ⟨S,by simpa using bill,?_⟩
  dsimp only
  change d.A = A at hA
  change d.F = scaled (F ∪ S) (Raw.height k) at hF
  rw [←hF]
  by_cases first : ∃ t : Turn G, t.Small d.F τ
  · obtain ⟨H,R,high,points,cov⟩ := d.reduce degree split ht he sm first
    rw [hA] at high cov
    rw [Fintype.card_coe] at size
    exact Or.inr ⟨H,R,high,points.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ size)) _),cov⟩
  · exact Or.inl first

#print axioms two_summand_reduce

end Green27.Sparse
