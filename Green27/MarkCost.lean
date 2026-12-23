import Green27.Proposition31

namespace Green27.Sparse
open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

namespace Word
variable {S T : Finset G} {a b : ℕ} {x y : G}

theorem empty : Word S a 0 := ⟨fun _ => 0,by simp,by simp⟩
theorem letter (hx : x ∈ S) : Word S 1 x := by
  let y : S := ⟨x,hx⟩
  refine ⟨fun z => if z=y then 1 else 0,?_,?_⟩
  · simp [apply_ite]
  · simp [ite_smul,y]

theorem extend (f : Word S a x) (sub : S ⊆ T) (le : a ≤ b) : Word T b x := by
  obtain ⟨h,hb,eq⟩ := f
  let embed : S → T := fun i => ⟨i.val,sub i.property⟩
  have inj : Function.Injective embed := fun _ _ e => Subtype.ext (congrArg (fun z : T => z.val) e)
  let w : T → ℤ := fun i => if m : i.val ∈ S then h ⟨i.val,m⟩ else 0
  have fw (i : S) : w (embed i) = h i := by simp [w,embed,i.property]
  have other (i : T) (no : i ∉ Set.range embed) : w i = 0 := by
    have n : i.val ∉ S := fun m => no ⟨⟨i.val,m⟩,Subtype.ext rfl⟩
    simp [w,n]
  refine ⟨w,?_,?_⟩
  · rw [← Fintype.sum_of_injective embed inj (fun i => (h i).natAbs) _
      (fun i no => by simp [other i no]) (fun i => by simp [fw])]
    exact hb.trans le
  · rw [← Fintype.sum_of_injective embed inj (fun i => h i • i.val) _
      (fun i no => by simp [other i no]) (fun i => by rw [fw])]
    exact eq

theorem add (u : Word S a x) (v : Word S b y) : Word S (a+b) (x+y) := by
  obtain ⟨f,le,rfl⟩ := u
  obtain ⟨g,le',rfl⟩ := v
  refine ⟨fun i => f i + g i,?_,?_⟩
  · exact (sum_le_sum (s:=univ) (fun i _ => Int.natAbs_add_le (f i) (g i))).trans
      (by rw [sum_add_distrib]; exact Nat.add_le_add le le')
  · simp only [add_smul,sum_add_distrib]

theorem neg (u : Word S a x) : Word S a (-x) := by
  obtain ⟨f,h,rfl⟩ := u
  exact ⟨fun i => -f i,by simpa using h,by simp⟩
end Word

/-- Two separate base heights. New letters enter the second list. -/
structure Frame (G : Type*) where
  B : Finset G
  S : Finset G
  b : ℕ
  s : ℕ
  posB : 0 < b
  posS : 0 < s

namespace Frame

variable (p : Frame G)

def Cheap (M : Finset G) (r : ℕ) (x : G) :=
  ∃ u v : G, Word p.B (p.b*r) u ∧ Word (p.S ∪ M) (p.s*r) v ∧ x = u+v

variable {p : Frame G} {M N : Finset G} {r s : ℕ} {x y : G}

theorem Cheap.incl (h : p.Cheap M r x) (sub : M ⊆ N) (le : r ≤ s) : p.Cheap N s x := by
  obtain ⟨a,b,c,d,e⟩ := h
  exact ⟨a,b,c.raise (Nat.mul_le_mul_left _ le),
    d.extend (union_subset_union Subset.rfl sub) (Nat.mul_le_mul_left _ le),e⟩

theorem Cheap.add (h : p.Cheap M r x) (g : p.Cheap M s y) : p.Cheap M (r+s) (x+y) := by
  obtain ⟨a,b,c,d,rfl⟩ := h
  obtain ⟨u,v,k,l,rfl⟩ := g
  refine ⟨a+u,b+v,?_,?_,by abel⟩
  · rw [mul_add]; exact c.add k
  · rw [mul_add]; exact d.add l

theorem Cheap.neg (h : p.Cheap M r x) : p.Cheap M r (-x) := by
  obtain ⟨a,b,c,d,rfl⟩ := h
  exact ⟨-a,-b,c.neg,d.neg,by abel⟩

theorem Cheap.sub (h : p.Cheap M r x) (g : p.Cheap M s y) : p.Cheap M (r+s) (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem mark (p : Frame G) (m : x ∈ M) : p.Cheap M 1 x :=
  ⟨0,x,Word.empty,(Word.letter (mem_union_right p.S m)).raise
    (by rw [mul_one]; exact p.posS), by simp⟩

theorem zero (p : Frame G) : p.Cheap M r 0 := ⟨0,0,Word.empty,Word.empty,by simp⟩

def Given (p : Frame G) (C M : Finset G) (r : ℕ) (z : G) :=
  ∃ u ∈ C, ∃ v ∈ C, p.Cheap M r (z-(u+v))

theorem Given.mono {C C' : Finset G} (a : p.Given C M r x) (c : C ⊆ C')
    (m : M ⊆ N) (e : r ≤ s) : p.Given C' N s x := by
  obtain ⟨u,h,v,k,d⟩ := a
  exact ⟨u,c h,v,c k,d.incl m e⟩

theorem Given.translation {C : Finset G} (a : p.Given C M r x)
    (f : p.Cheap M s (y-x)) : p.Given C M (s+r) y := by
  obtain ⟨u,h,v,k,d⟩ := a
  exact ⟨u,h,v,k,by rw [← sub_add_sub_cancel y x]; exact f.add d⟩
end Frame

#print axioms Frame.Given.translation
#print axioms Frame.mark

end Green27.Sparse
