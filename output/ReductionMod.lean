import Green27NewChapters
set_option maxHeartbeats 1200000
namespace Green27.Repair.ReductionMod
open Finset Layers
open scoped Classical
noncomputable section
variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] [DecidableEq K] [Fintype K]
abbrev Source (I K : Type) := (I → ℤ) × K × K
variable {M n : ℕ} {c : I → K}

def reduce (I K : Type) [Field K] (M : ℕ) :
    Source I K →+ (I → ZMod M) × K × K where
  toFun x := (fun i => (x.1 i : ZMod M), x.2)
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

def box (n : ℕ) (x : Source I K) := ∀ i, 0 ≤ x.1 i ∧ x.1 i ≤ n

theorem faithful (cap : 2*n < M) {a b : Source I K} (x : box n a) (y : box n b)
    (e : reduce I K M a = reduce I K M b) : a=b := by
  refine Prod.ext (funext fun i => ?_) (congrArg (fun z : (I → ZMod M) × K × K => z.2) e)
  have m : (a.1 i : ZMod M) = (b.1 i : ZMod M) :=
    congrFun (congrArg Prod.fst e) i
  have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd (a.1 i-b.1 i) M).mp
    (by rw [Int.cast_sub,m,sub_self])
  obtain ⟨u,v⟩ := x i
  obtain ⟨s,t⟩ := y i
  obtain ⟨k,hk⟩ := dvd
  rcases lt_trichotomy k 0 with k0|k0|k0
  · nlinarith [show k ≤ -1 by omega,show (n:ℤ) < M by omega]
  · rw [k0,mul_zero] at hk;exact sub_eq_zero.mp hk
  nlinarith [show 1 ≤ k by omega,show (n:ℤ) < M by omega]

theorem one {x : Source I K} (hx : x ∈ Layers.set c) : box 1 x := by
  obtain ⟨⟨j,z⟩,_,rfl⟩ := mem_image.mp hx
  intro i
  simp [point,basis]
  split <;> norm_num

theorem sum_bound {S : Finset (Source I K)} (sub : S ⊆ Layers.set c)
    (s : Multiset S) (i : I) :
    0 ≤ (s.map Subtype.val).sum.1 i ∧ (s.map Subtype.val).sum.1 i ≤ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    have k := one (sub x.property) i
    rw [Multiset.map_cons,Multiset.sum_cons,Prod.fst_add,Pi.add_apply,Multiset.card_cons]
    omega

theorem reduce_layers (c : I → K) (p : 2 ≤ n) (cap : 2*n < M) :
    let A := Layers.set c
    let f := reduce I K M
    Set.InjOn f (A : Set _) ∧
    (∀ x ∈ A, ∀ y ∈ A, ∀ u ∈ A, ∀ v ∈ A, f x+f y=f u+f v ↔ x+y=u+v) ∧
    ∀ B ⊆ A.image f, ∃ S ⊆ A, S.image f=B ∧ S.card=B.card ∧
      ∀ h : ℕ, h ≤ n → (sumset S h).card ≤ (sumset B h).card := by
  intro A f
  have inj : Set.InjOn f (A : Set _) := by
    intro x hx y hy e
    exact faithful (by omega : 2*1 < M) (one hx) (one hy) e
  have two (x) (hx : x ∈ A) (y) (hy : y ∈ A) : box n (x+y) := by
    intro i
    have u := one hx i
    have v := one hy i
    rw [Prod.fst_add,Pi.add_apply]
    omega
  refine ⟨inj,?_,?_⟩
  · intro x hx y hy u hu v hv
    rw [← map_add,← map_add]
    exact ⟨faithful cap (two x hx y hy) (two u hu v hv),congrArg f⟩
  intro B sub
  let S := A.filter fun x => f x ∈ B
  have sa : S ⊆ A := filter_subset _ _
  have im : S.image f=B := by
    ext b
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hx).2
    intro hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (sub hb)
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨hx,hb⟩,rfl⟩
  refine ⟨S,sa,im,by rw [← im,card_image_of_injOn (inj.mono (Finset.coe_subset.mpr sa))],?_⟩
  intro h l
  have boxS (a) (ha : a ∈ sumset S h) : box n a := by
    obtain ⟨t,_,rfl⟩ := mem_image.mp ha
    intro i
    have z := sum_bound sa (t : Multiset S) i
    rw [Sym.card_coe] at z
    exact ⟨z.1,z.2.trans (by exact_mod_cast l)⟩
  have u : (sumset S h).image f ⊆ sumset B h := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hy
    let k (x : S) : B := ⟨f x.val,(mem_filter.mp x.property).2⟩
    refine mem_image.mpr ⟨Sym.map k t,mem_univ _,?_⟩
    rw [Sym.coe_map,Multiset.map_map,map_multiset_sum,Multiset.map_map]
    rfl
  have r : Set.InjOn f (sumset S h : Set _) :=
    fun x hx y hy => faithful cap (boxS x hx) (boxS y hy)
  simpa only [card_image_of_injOn r] using card_le_card u
end
end Green27.Repair.ReductionMod
#print axioms Green27.Repair.ReductionMod.reduce_layers
