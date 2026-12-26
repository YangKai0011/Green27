import Green27.RichGrowth

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
namespace Selected
open Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G]
namespace Table
variable {A : Finset G} {f : G × G → G × G}
open Additive
def heavy (A : Finset G) (R : ℕ) :=
  ((A ×ˢ A).image fun p => p.1-p.2).filter fun d => d ≠ 0 ∧ R < (freq A d).card

def bad (A : Finset G) (R : ℕ) (f : G × G → G × G) :=
  (chosen A).filter fun p => ∃ x ∈ ends f p, ∃ z,
    (lft f p x=z ∨ rgt f p x=z) ∧ R < (freq A (x-z)).card

theorem witness (H : Links A f) {R : ℕ} (p) (h : p ∈ bad A R f) :
    ∃ (d x w : G), d ∈ heavy A R ∧ x ∈ freq A d ∧ w ∈ freq A d ∧
      x ∈ ends f p ∧ mate f p x=w-d := by
  obtain ⟨hp,x,hx,z,t,l⟩ := mem_filter.mp h
  have k := incident H hp hx
  have v := inside H p hp
  obtain ⟨m,u,b⟩ := k.mem
  have nz : x ≠ z := t.elim (fun a => a ▸ k.distinct.2.1)
    (fun a => a ▸ k.distinct.2.2.1)
  have zA : z ∈ A := t.elim (fun a => a ▸ v u) (fun a => a ▸ v b)
  let w := x+mate f p x-z
  have wa : w ∈ A := by
    unfold w
    rw [k.eq]
    rcases t with rfl|rfl
    · rw [add_sub_cancel_left];exact v b
    rw [add_sub_cancel_right];exact v u
  have e : w-(x-z)=mate f p x := by unfold w;abel
  refine ⟨x-z,x,w,mem_filter.mpr ⟨mem_image.mpr ⟨(x,z),mem_product.mpr ⟨v hx,zA⟩,rfl⟩,
    sub_ne_zero.mpr nz,l⟩,mem_filter.mpr ⟨v hx,by rwa [sub_sub_cancel]⟩,
    mem_filter.mpr ⟨wa,by rw [e];exact v m⟩,hx,e.symm⟩

theorem discard (H : Links A f) (R : ℕ) :
    (bad A R f).card ≤ 2*∑ d ∈ heavy A R, (freq A d).card^2 := by
  choose! d x w k using fun p h => witness H (R:=R) p h
  apply tail_count A _ _ x w d (fun p h => ⟨(k p h).1,(k p h).2.1,(k p h).2.2.1⟩)
  intro v a b
  refine (card_le_card ?_).trans (twice H a (b-v))
  intro p hp
  obtain ⟨h,rfl,rfl,rfl⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp h).1,(k p h).2.2.2.1⟩,(k p h).2.2.2.2⟩

theorem safe {S : Finset G} {R : ℕ} (H : Links A f) (sub : S ⊆ A) :
    let T := retained (chosen A \ bad A R f) (ends f) S
    ∃ C : On A S f T, C.frame.bounded R := by
  intro T
  have onT : On A S f T :=
    ⟨H,fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1,fun _ h => (mem_filter.mp h).2⟩
  refine ⟨onT,onT.bounded_of_freq sub _ ?_⟩
  intro x z j h t
  by_contra! n
  have k := onT.inc x j h
  obtain ⟨a,b⟩ := mem_sdiff.mp (mem_filter.mp j.property).1
  apply b
  refine mem_filter.mpr ⟨a,x.val,(mem_filter.mp h).2,z.val,?_,n⟩
  rcases t with rfl|rfl
  · exact .inl (onT.read x j h _ k.mem.2.1).symm
  exact .inr (onT.read x j h _ k.mem.2.2).symm
end Table
end Selected

namespace Selected
open Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G]
open System Geometry Duality Module
variable {S : Finset G} {δ σ K : ℝ}
open Table
theorem difference_tail (dp : 0 < δ) (du : δ < 1/2) (sp : 0 < σ) (su : σ ≤ 1/2) (kp : 1 ≤ K) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G) (R : ℕ),
      N ≤ A.card → (R:ℝ) ≤ K*(A.card:ℝ)^(1/2-σ) →
      δ*(A.card:ℝ)^2 ≤ ((A.card.choose 2:ℕ):ℝ)-(restricted A).card →
      δ*(A.card:ℝ)^2/4 ≤ (↑(∑ d ∈ heavy A R, (freq A d).card^2):ℝ) ∨
        ∃ S ⊆ A, δ*A.card/4 ≤ (S.card:ℝ) ∧ growth A.card R C S := by
  obtain ⟨N,C,n2,cp,h⟩ := transfer dp du sp su kp
  refine ⟨N,C,cp,?_⟩
  intro G _ _ A R hn up dense
  apply or_iff_not_imp_left.mpr
  intro tail
  obtain ⟨f,i,j⟩ := successors A
  have H : Links A f := ⟨i,j⟩
  let E := chosen A \ bad A R f
  have inside' (p) (hp : p ∈ E) := inside H p (mem_sdiff.mp hp).1
  have four' (p) (hp : p ∈ E) := four H p (mem_sdiff.mp hp).1
  have lin (S) (sub : S ⊆ A) (x) (m : x ∈ S) :
      (through (retained E (ends f) S) (ends f) x).card ≤ 2*S.card := by
    refine (card_le_card ?_).trans (linear H S sub x m)
    intro p hp
    simp only [E,through,retained,mem_sdiff,mem_filter] at hp ⊢
    tauto
  have ed : δ*(A.card:ℝ)^2/2 ≤ (E.card:ℝ) := by
    have v := card_sdiff_add_card_eq_card (show bad A R f ⊆ chosen A from filter_subset _ _)
    have z : (E.card:ℝ)+(bad A R f).card = (chosen A).card := by exact_mod_cast v
    have d : ((bad A R f).card:ℝ) ≤ 2*↑(∑ d ∈ heavy A R, (freq A d).card^2) := by
      exact_mod_cast discard H R
    linarith only [z,d,tail,dense_chosen dp dense]
  obtain ⟨S,sub,sz,_,low⟩ := prune A E (ends f) inside' four' lin δ dp (by linarith)
    (card_pos.mp (by omega)) ed
  obtain ⟨t,b⟩ := safe (R:=R) H sub
  exact ⟨S,sub,sz,h G A S R hn up sub sz _ t.frame (t.min_degree low) b t.additive⟩
end Selected

end
end Green27.Repair
#print axioms Green27.Repair.Selected.Table.discard
#print axioms Green27.Repair.Selected.Table.safe
#print axioms Green27.Repair.Selected.difference_tail
