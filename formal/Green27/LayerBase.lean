import Green27.RichPrune

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
namespace Layers
variable {I K : Type} [DecidableEq I] [Field K] [DecidableEq K] {c : I → K}
structure Admissible (c : I → K) : Prop where
  inj : Function.Injective c
  nonzero : ∀ i, c i ≠ 0
  sums : ∀ i j, c i + c j ≠ 0
  two : (2:K) ≠ 0

def basis (i : I) (j : I) : ℤ := if i=j then 1 else 0
def point (c : I → K) (p : I × K) : (I → ℤ) × K × K :=
  (basis p.1,p.2,c p.1*p.2^2)

theorem indices {i j k l : I} (h : basis i+basis j=basis k+basis l) :
    (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by
  have eq (u v : I) (b : basis u = basis v) : u=v := by
    by_contra n
    have t := congrFun b v
    simp [basis,n] at t
  by_cases a : i=k
  · subst k; exact .inl ⟨rfl,eq _ _ (add_left_cancel h)⟩
  by_cases b : i=l
  · subst l;rw [add_comm (basis k)] at h
    exact .inr ⟨rfl,eq _ _ (add_left_cancel h)⟩
  have t := congrFun h i
  simp [basis,Ne.symm a,Ne.symm b] at t
  split at t <;> omega

theorem index_diff {i j k l : I} (h : basis i-basis j=basis k-basis l) :
    (i=k ∧ j=l) ∨ (i=j ∧ k=l) := by
  rcases indices (show basis i+basis l=basis k+basis j by
    linear_combination (norm:=abel) h) with a|b
  · exact .inl ⟨a.1,a.2.symm⟩
  exact .inr ⟨b.1,b.2.symm⟩

theorem injective (c : I → K) : Function.Injective (point c) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  simp only [point,Prod.mk.injEq] at h
  have t := congrFun h.1 i
  by_cases a : j=i
  · exact Prod.ext a.symm h.2.1
  simp [basis,a] at t

def flipX (a b x y : K) := 2*b*(x+y)/(a+b)-x
def flipY (a b x y : K) := x+y-flipX a b x y

theorem flip_sum (h : Admissible c) (i j : I) (x y : K) :
    point c (i,x)+point c (j,y) =
    point c (i,flipX (c i) (c j) x y) + point c (j,flipY (c i) (c j) x y) := by
  simp only [point,Prod.mk_add_mk,Prod.mk.injEq,flipY,flipX]
  exact ⟨trivial,by ring,by have := h.sums i j;field_simp;ring⟩

theorem flip_eq (h : Admissible c) (i j : I) (x y : K) :
    flipX (c i) (c j) x y = x ↔ c i*x = c j*y := by
  rw [flipX,sub_eq_iff_eq_add,div_eq_iff (h.sums i j)]
  constructor
  · intro t
    apply mul_left_cancel₀ h.two
    linear_combination -t
  intro t
  linear_combination -2*t

theorem roots (h : Admissible c) {i j : I} {x y u v : K}
    (eq : point c (i,x)+point c (j,y)=point c (i,u)+point c (j,v)) :
    (x=u ∧ y=v) ∨ (u=flipX (c i) (c j) x y ∧ v=flipY (c i) (c j) x y) := by
  simp only [point,Prod.mk_add_mk,Prod.mk.injEq] at eq
  obtain ⟨_,e,k⟩ := eq
  have q : (x-u)*((c i+c j)*(x+u)-2*c j*(x+y))=0 := by
    linear_combination k - c j*(y+v+x-u)*e
  rcases mul_eq_zero.mp q with t|t
  · have r := sub_eq_zero.mp t
    exact .inl ⟨r,by linear_combination e-r⟩
  have r : u=flipX (c i) (c j) x y := by
    rw [flipX,eq_sub_iff_add_eq,eq_div_iff (h.sums i j)]
    linear_combination t
  exact .inr ⟨r,by rw [flipY,← r]; linear_combination -e⟩

theorem within (h : Admissible c) {i j k : I} {x y u v : K}
    (eq : point c (i,x)+point c (i,y)=point c (j,u)+point c (k,v)) :
    ((i,x)=(j,u) ∧ (i,y)=(k,v)) ∨ ((i,x)=(k,v) ∧ (i,y)=(j,u)) := by
  have t := indices (i:=i) (j:=i) (k:=j) (l:=k) (congrArg Prod.fst eq)
  obtain ⟨rfl,rfl⟩ : i=j ∧ i=k := by tauto
  rcases roots h eq with a|⟨a,b⟩
  · simp [a.1,a.2]
  have f : flipX (c i) (c i) x y = y := by
    rw [flipX,sub_eq_iff_eq_add,div_eq_iff (h.sums i i)]
    ring
  simp [a,b,flipY,f]
end Layers

namespace Layers
variable {I K : Type} [DecidableEq I] [Field K] [DecidableEq K] {c : I → K}
variable [Fintype I] [Fintype K]
def set (c : I → K) := (univ : Finset (I × K)).image (point c)
theorem size (c : I → K) : (set c).card = Fintype.card I * Fintype.card K := by
  rw [set,card_image_of_injective _ (injective c),card_univ,Fintype.card_prod]
theorem mem (p : I × K) : point c p ∈ set c := mem_image_of_mem _ (mem_univ p)

theorem repeated_iff (h : Admissible c) (i j : I) (x y : K) :
    Additive.repeated (set c) (point c (i,x)) (point c (j,y)) ↔
      i ≠ j ∧ c i*x ≠ c j*y := by
  constructor
  · rintro ⟨_,a,ha,b,hb,_,eq,other⟩
    obtain ⟨⟨k,u⟩,_,rfl⟩ := mem_image.mp ha
    obtain ⟨⟨l,v⟩,_,rfl⟩ := mem_image.mp hb
    have n : i ≠ j := by
      rintro rfl
      exact other ((within h eq).imp (fun z => ⟨congrArg _ z.1,congrArg _ z.2⟩)
        (fun z => ⟨congrArg _ z.1,congrArg _ z.2⟩))
    refine ⟨n,fun t => ?_⟩
    have f := (flip_eq h i j x y).mpr t
    have e (a b : K) (w : point c (i,x)+point c (j,y)=point c (i,a)+point c (j,b)) :
        x=a ∧ y=b := by
      rcases roots h w with z|⟨z,r⟩
      · exact z
      simp [z,r,flipY,f]
    rcases indices (i:=i) (j:=j) (k:=k) (l:=l) (congrArg Prod.fst eq) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · obtain ⟨rfl,rfl⟩ := e _ _ eq
      exact other (.inl ⟨rfl,rfl⟩)
    rw [add_comm (point c (j,u))] at eq
    obtain ⟨rfl,rfl⟩ := e _ _ eq
    exact other (.inr ⟨rfl,rfl⟩)
  rintro ⟨n,t⟩
  have cross (a b : K) : point c (i,a) ≠ point c (j,b) :=
    fun e => n (congrArg Prod.fst (injective c e))
  refine ⟨cross x y,_,mem _,_,mem _,cross _ _,flip_sum h _ _ _ _,?_⟩
  rintro (⟨e,_⟩|⟨e,_⟩)
  · exact t ((flip_eq h _ _ _ _).mp (congrArg Prod.snd (injective c e.symm)))
  exact cross _ _ e

theorem partners (h : Admissible c) (i : I) (x : K) :
    ((set c).filter (Additive.repeated (set c) (point c (i,x)))).card =
      (Fintype.card I-1)*(Fintype.card K-1) := by
  let T := (univ : Finset (I × K)).filter fun z => i ≠ z.1 ∧ c i*x ≠ c z.1*z.2
  have m : (set c).filter (Additive.repeated (set c) (point c (i,x))) = T.image (point c) := by
    ext w
    simp only [T,set,mem_filter,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨⟨⟨j,y⟩,rfl⟩,b⟩
      exact ⟨(j,y),(repeated_iff h i j x y).mp b,rfl⟩
    rintro ⟨⟨j,y⟩,b,rfl⟩
    exact ⟨⟨(j,y),rfl⟩,(repeated_iff h i j x y).mpr b⟩
  rw [m,card_image_of_injective _ (injective c)]
  let J := (univ : Finset I).erase i
  have e (j : I) (hj : j ∈ J) :
      (T.filter fun p => p.1=j).card = Fintype.card K-1 := by
    let r := c i*x/c j
    have n := (mem_erase.mp hj).1.symm
    have u : T.filter (fun p => p.1=j) =
        ((univ : Finset K).erase r).image (fun y => (j,y)) := by
      ext ⟨k,y⟩
      by_cases z : k=j
      · subst k
        have b : y ≠ r ↔ c i*x ≠ c j*y := by
          unfold r
          rw [ne_comm (a:=y),Ne,div_eq_iff (h.nonzero j),mul_comm y]
        simp [T,n,b]
      simp [T,z,Ne.symm z]
    rw [u,card_image_of_injective _ (fun _ _ eq => congrArg Prod.snd eq),
      card_erase_of_mem (mem_univ _),card_univ]
  have u := sum_card_fiberwise_eq_card_filter T J Prod.fst
  rw [filter_eq_self.mpr (by
    intro z hz; exact mem_erase.mpr ⟨(mem_filter.mp hz).2.1.symm,mem_univ _⟩)] at u
  rw [← u,sum_congr rfl e,sum_const,smul_eq_mul]
  simp [J]
end Layers

end
end Green27.Repair
#print axioms Green27.Repair.Layers.injective
#print axioms Green27.Repair.Layers.flip_sum
#print axioms Green27.Repair.Layers.roots
#print axioms Green27.Repair.Layers.within
#print axioms Green27.Repair.Layers.repeated_iff
#print axioms Green27.Repair.Layers.partners
