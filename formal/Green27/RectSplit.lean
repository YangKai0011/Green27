import Green27.RectAbsorb

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Pieces
open Green27.Sparse.Field
variable {G I : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] [Fintype I] [DecidableEq I]
  (p : Frame G) (label : V → G) (s : I → Bool)
def letter (i : I) (v : V) := if s i then label v else -label v
def ball (M : Finset G) (r : ℕ) := univ.filter (p.Cheap M r)
def ok (w : I → V) (M : Finset G) (h : ℕ) (N : V → Finset V) (T : Finset I) :=
  p.Cheap M h (Split.mass w (letter label s) T) ∧
  (∀ i ∈ T, ∀ j ∈ T, w j ∈ N (w i)) ∧
  ((∀ i ∈ T, ∀ j ∈ T, w i=w j → s i=s j) ∨
    ∃ i j, T={i,j} ∧ w i=w j ∧ s i≠s j)

theorem cost {B : Finset V} {w : I → V} {M : Finset G} (h : ∀ i ∈ B, label i ∈ M)
    (T : Finset I) (hit : ∀ i ∈ T, w i ∈ B) :
    p.Cheap M T.card (Split.mass w (letter label s) T) := by
  induction T using Finset.induction_on with
  | empty => simpa [Split.mass] using (p.zero (M:=M) (r:=0))
  | @insert i T hi ih =>
    have b := p.mark (h _ (hit i (mem_insert_self _ _)))
    have e : p.Cheap M 1 (letter label s i (w i)) := by
      unfold letter;split;exact b;exact b.neg
    rw [card_insert_of_notMem hi,Split.mass,sum_insert hi,add_comm T.card]
    exact e.add (ih (fun j m => hit _ (mem_insert_of_mem m)))

theorem cut {d q r : ℕ} (n : Fintype.card I=8) (qp : 0 < q) (rp : 1 ≤ r)
    (room : (Petal.complexity (Fintype.card V):ℝ)*q < Real.exp ((r:ℝ)/(q:ℝ)^8))
    (M : Finset G) {h : ℕ} (hp : 1 ≤ h) :
    ∃ (S : Finset V) (N : V → Finset V),
      q*S.card ≤ d*Fintype.card V ∧ (∀ x, x ∈ N x ∧ (N x).card ≤ 1+d*Petal.dstep r) ∧
      (∀ x y, y ∈ N x → x ∈ N y) ∧
      ∀ (w : I → V) (R : Finset I), R.card ≤ d →
        p.Cheap M h (Split.mass w (letter label s) R) →
        Divides R (ok p label s w (M ∪ S.image label) (10^d*h) N) := by
  induction d generalizing h M with
  | zero =>
    refine ⟨∅,fun x => {x},by simp,by simp,by simp [eq_comm],?_⟩
    intro w R hn _
    have a := card_eq_zero.mp (by omega : R.card=0)
    rw [a];apply Divides.single <;> simp [ok,Split.mass,Frame.zero]
  | succ d ih =>
    let f := letter label s
    let W := Split.layer f (ball p M h)
    obtain ⟨B,b,hit⟩ := Petal.sample W n qp room
    let U := M ∪ B.image label
    obtain ⟨S,N,sz,bd,sym,rec⟩ := ih U (h:=10*h) (by omega)
    let C (x : V) := N x ∪ Petal.raw W r x
    have incl (x) : N x ⊆ C x := subset_union_left
    refine ⟨B ∪ S,C,?_,?_,?_,?_⟩
    · refine (Nat.mul_le_mul_left q (card_union_le _ _)).trans ?_
      rw [mul_add,add_mul,one_mul,add_comm (q*B.card)]
      exact Nat.add_le_add sz b
    · intro x
      exact ⟨incl x (bd x).1,(card_union_le _ _).trans ((Nat.add_le_add
        (bd x).2 (Petal.raw_bound W rp n x)).trans (by rw [add_mul,one_mul,add_assoc]))⟩
    · intro x y t
      rcases mem_union.mp t with l|l
      · exact incl y (sym _ _ l)
      obtain ⟨R,w,a,b,c⟩ := (Petal.raw_spec _ _).mp l
      exact mem_union_right _ ((Petal.raw_spec _ _).mpr ⟨R,w,a,c,b⟩)
    intro w R hR good
    rw [image_union,← union_assoc,pow_succ,mul_assoc]
    let H := U ∪ S.image label
    let k := 10^d*(10*h)
    let P := ok p label s w H k C
    have empty : P ∅ := by simp [P,ok,Split.mass,Frame.zero]
    have restart (T : Finset I) (small : T.card ≤ d) (price : p.Cheap U (10*h) (Split.mass w f T)) :
        Divides T P := (rec w T small price).weaken (fun _ a =>
          ⟨a.1,fun i hi j hj => incl _ (a.2.1 i hi j hj),a.2.2⟩)
    have old : p.Cheap U h (Split.mass w f R) := good.incl subset_union_left le_rfl
    by_cases cancel : ∃ i ∈ R, ∃ j ∈ R, w i=w j ∧ s i≠s j
    · obtain ⟨i,hi,j,hj,a,b⟩ := cancel
      have ne : i ≠ j := fun e => b (congrArg _ e)
      have z : Split.mass w f {i,j}=0 := by
        simp only [Split.mass,sum_insert (notMem_singleton.mpr ne),sum_singleton,f,letter,a]
        cases t : s i <;> cases u : s j <;> simp [t,u] at b ⊢
      have sub : ({i,j} : Finset I) ⊆ R := insert_subset hi (singleton_subset_iff.mpr hj)
      apply Divides.glue sub
      · apply Divides.single _ empty
        refine ⟨?_,?_,.inr ⟨i,j,rfl,a,b⟩⟩
        · change p.Cheap H k (Split.mass w f {i,j})
          rw [z];exact p.zero
        intro x hx y hy
        have q : w y=w x := by simp only [mem_insert,mem_singleton] at hx hy;grind
        rw [q];exact incl _ (bd _).1
      have l : Split.mass w f (R \ {i,j}) = Split.mass w f R := by
        have r : Split.mass w f (R \ {i,j}) + Split.mass w f {i,j} = Split.mass w f R := sum_sdiff sub
        simpa only [z,add_zero] using r
      apply restart _ (by have v := card_sdiff_add_card_eq_card sub; rw [card_pair ne] at v;omega)
      rw [l];exact old.incl Subset.rfl (by omega)
    push Not at cancel
    by_cases pack : ∃ T, (T : Finset I).Nonempty ∧ T ⊂ R ∧ Petal.packing (Petal.family (W R) R T w) r
    · obtain ⟨T,ne,proper,a⟩ := pack
      obtain ⟨v,hv,eq,t⟩ := hit R T w a
      have t1 : p.Cheap M h (Split.mass v f R) := (mem_filter.mp (mem_filter.mp hv).2).2
      have l := cost p label s (M:=U) (fun _ x => mem_union_right _ (mem_image_of_mem _ x)) _ t
      have mass : Split.mass w f T=Split.mass v f T := sum_congr rfl (fun i m => by rw [eq i m])
      have z (u : I → V) : Split.mass u f (R \ T)+Split.mass u f T=Split.mass u f R :=
        sum_sdiff proper.1
      have price : p.Cheap U (h+(R \ T).card) (Split.mass w f T) := by
        rw [mass,show Split.mass v f T=Split.mass v f R-Split.mass v f (R \ T) by
          rw [← z v];abel]
        exact (t1.incl subset_union_left le_rfl).sub l
      have u := card_lt_card proper
      have y := card_pos.mpr ne
      have a := card_sdiff_add_card_eq_card proper.1
      have k := (card_le_univ (R \ T)).trans_eq n
      apply Divides.glue proper.1 (restart _ (by omega) (price.incl Subset.rfl (by omega)))
      apply restart _ (by omega)
      rw [show Split.mass w f (R \ T)=Split.mass w f R-Split.mass w f T by rw [← z w];abel]
      exact (old.sub price).incl Subset.rfl (by omega)
    have rem : w ∈ Petal.residual (W R) R r := by
      simp only [Petal.residual,mem_filter]
      refine ⟨?_,fun T ne pr t => pack ⟨T,ne,pr,t⟩⟩
      simp only [W,Split.layer,ball,mem_filter,mem_univ,true_and];exact good
    apply Divides.single _ empty
    refine ⟨old.incl subset_union_left ?_,fun i hi j hj => mem_union_right _ ?_,.inl cancel⟩
    · exact le_trans (by omega : h ≤ 10*h) (le_mul_of_one_le_left (by omega) (one_le_pow₀ (by decide)))
    exact (Petal.raw_spec _ _).mpr ⟨R,w,rem,mem_image_of_mem w hi,mem_image_of_mem w hj⟩
end Pieces
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Pieces.cut

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Pieces
open Green27.Sparse.Field
variable {G I : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] [Fintype I] [DecidableEq I]
  (p : Frame G) (label : V → G) (s : I → Bool)
theorem eight {n : ℕ} (h : Scale n) (cnt : (Fintype.card V:ℝ) ≤ (n:ℝ)^alphabetExp)
    (i : Fintype.card I=8) :
    ∃ (S : Finset V) (N : V → Finset V),
      (S.card:ℝ) ≤ 8*(n:ℝ)^(0.4998:ℝ) ∧
      (∀ x, x ∈ N x ∧ ((N x).card:ℝ) ≤ (n:ℝ)^(0.023:ℝ)) ∧
      (∀ x y, y ∈ N x → x ∈ N y) ∧
      ∀ w : I → V, p.Cheap ∅ 4 (Split.mass w (letter label s) univ) →
        Divides univ (ok p label s w (S.image label) (10^8*4) N) := by
  obtain ⟨S,N,k,a,b,c⟩ := cut p label s (d:=8) i (qbound h).1 (pbound h).1
    (sample_room h ⟨Nat.cast_nonneg _,cnt⟩) ∅ (h:=4) (by decide)
  refine ⟨S,N,?_,?_,b,?_⟩
  · have t : (Q n:ℝ)*S.card ≤ 8*(Fintype.card V:ℝ) := by exact_mod_cast k
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos h.pos (0.0003:ℝ))
    rw [mul_left_comm,mul_comm ((n:ℝ)^(0.0003:ℝ)) (_^(0.4998:ℝ)),← Real.rpow_add h.pos,
      show (0.4998:ℝ)+0.0003=alphabetExp by norm_num [alphabetExp]]
    exact (mul_le_mul_of_nonneg_right (qbound h).2.1 (Nat.cast_nonneg _)).trans
      (t.trans (mul_le_mul_of_nonneg_left cnt (by norm_num)))
  · intro x
    refine ⟨(a x).1,le_trans ?_ (raw_cost h).2.2⟩
    exact Nat.cast_le.mpr ((a x).2.trans (Nat.le_mul_of_pos_left _ (qbound h).1))
  intro w z
  simpa only [empty_union] using c w univ (by rw [card_univ,i]) z
end Pieces

open Green27.Sparse.Field
theorem short_lists (K ε κ : ℝ) (pK : 0 < K) (ep : 0 < ε) (kp : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n p : ℕ) [Fact p.Prime], 2 ≤ n →
      ∀ (D : Finset (ZMod p)) (L : Marks p), (D.card:ℝ) ≤ K*Real.sqrt n →
      L.allowed n K → Real.log p ≤ C*Real.sqrt n ∨
        ∃ t : ZMod p, t≠0 ∧ (∀ i ∈ D, |phase t i| ≤ ε) ∧
          ∀ z, L.contains z → |phase t z| ≤ (n:ℝ)^(-κ) := by
  let q := max 2 ⌈1/ε⌉₊
  have q2 : 2 ≤ q := le_max_left _ _
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have l := Real.log_nonneg q1
  refine ⟨K*Real.log q+fee (max K 1) κ,add_pos_of_nonneg_of_pos (by positivity)
    (fee_pos (by positivity) kp),?_⟩
  intro n p hp hn D L d u
  obtain ⟨I,g,f,b,e⟩ := boxes L hn pK kp u
  let key (x : ZMod p) := (f x,bin D q (by omega) x)
  by_cases h : Function.Injective key
  · left
    haveI : Nonempty I := ⟨f 0⟩
    have m := Fintype.card_le_of_injective _ h
    rw [ZMod.card,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] at m
    have t := Real.log_le_log (by exact_mod_cast hp.out.pos : 0 < (p:ℝ)) (Nat.cast_le.mpr m)
    rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow] at t
    linarith only [b,t,mul_le_mul_of_nonneg_right d l]
  right
  obtain ⟨x,y,eq,ne⟩ := Function.not_injective_iff.mp h
  have a := Field.same q2 ne (congrArg Prod.snd eq)
  refine ⟨x-y,sub_ne_zero.mpr ne,fun i hi => (a i hi).trans ?_,
    fun z hz => (e _ _ (congrArg Prod.fst eq) _ hz).trans (width_small hn kp).1⟩
  have t : 1/ε ≤ q := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  rw [div_le_iff₀ ep] at t
  rw [div_le_iff₀ (by positivity)]
  linarith
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Pieces.eight
#print axioms Green27.Repair.Rectangle.short_lists
