import Green27.RectRecovery

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Sampling
variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
def marks (P : I → Finset J) (f : I → J → K) (T : Finset J) (i : I) :=
  ((P i) ∩ T).image (f i)

theorem columns (S : Finset I) (U : Finset J) (ne : U.Nonempty)
    (P : I → Finset J) (f : I → J → K) (m : ℕ) (c : ℝ) (p : 0 ≤ c)
    (wide : ∀ i ∈ S, ∀ W : Finset K, W.card ≤ m →
      c*U.card ≤ ((U.filter (fun j => j ∈ P i ∧ f i j ∉ W)).card:ℝ)) :
    ∃ T ⊆ U, T.card ≤ m ∧ (m:ℝ)*S.card*c ≤ ∑ i ∈ S, ((marks P f T i).card:ℝ) := by
  induction m with
  | zero => exact ⟨∅,empty_subset _,by simp,by simp [marks]⟩
  | succ m ih =>
    obtain ⟨T,b,t,h⟩ := ih (fun i a W w => wide i a W (by omega))
    let hit (i : I) (j : J) := j ∈ P i ∧ f i j ∉ marks P f T i
    have a (i) (hi : i ∈ S) : c*U.card ≤ ((U.filter (hit i)).card:ℝ) :=
      wide i hi _ (card_image_le.trans ((card_le_card inter_subset_right).trans (by omega)))
    let F (j : J) := S.filter (fun i => hit i j)
    have sum := sum_le_sum a
    rw [sum_const,nsmul_eq_mul,← Nat.cast_sum,Greedy.double_count S U hit,Nat.cast_sum] at sum
    obtain ⟨j,hj,v⟩ := exists_le_of_sum_le (s:=U) (f:=fun _ => S.card*c)
      (g:=fun j => ((F j).card:ℝ)) ne (by
        rw [sum_const,nsmul_eq_mul]
        unfold F;linarith only [sum])
    refine ⟨insert j T,insert_subset hj b,(card_insert_le _ _).trans (by omega),?_⟩
    have grow (i : I) : ((marks P f T i).card:ℝ) + bit (hit i j) ≤ (marks P f (insert j T) i).card := by
      by_cases e : hit i j
      · obtain ⟨g,l⟩ := e
        have y : marks P f (insert j T) i = insert (f i j) (marks P f T i) := by
          unfold marks
          rw [show P i ∩ insert j T = insert j (P i ∩ T) by ext; simp;grind,image_insert]
        rw [y,card_insert_of_notMem l,Nat.cast_add,Nat.cast_one,bit,if_pos (show hit i j from ⟨g,l⟩)]
      rw [bit,if_neg e,add_zero]
      exact Nat.cast_le.mpr (card_le_card (image_mono (f i) (fun v h => mem_inter.mpr ⟨(mem_inter.mp h).1,mem_insert_of_mem (mem_inter.mp h).2⟩)))
    have k : (∑ i ∈ S, bit (hit i j)) = ((F j).card:ℝ) := by
      unfold F;rw [card_filter,Nat.cast_sum]
      apply sum_congr rfl;intro i _;by_cases n : hit i j <;> simp [bit,n]
    have u := sum_le_sum (s:=S) fun i _ => grow i
    rw [sum_add_distrib,k] at u
    rw [Nat.cast_succ]
    linarith only [h,v,u]

def served (S : Finset I) (W : I → Finset K) (B : Finset K) :=
  S.filter fun i => ¬Disjoint (W i) B

theorem stage (S : Finset I) (P : Finset K) (W : I → Finset K) (m : ℕ) (r : ℕ)
    (inc : ∀ i ∈ S, W i ⊆ P) (sz : ∀ i ∈ S, (W i).card ≤ m)
    (room : P.card ≤ r*m) (mp : 0 < m) :
    ∃ B ⊆ P, B.card ≤ r ∧ ∑ i ∈ S, (W i).card ≤ 2*m*(served S W B).card := by
  let total := ∑ i ∈ S, (W i).card
  by_cases empty : P=∅
  · refine ⟨∅,empty_subset _,by simp,?_⟩
    have z (i) (h : i ∈ S) : (W i).card=0 := by
      have := card_le_card (inc _ h);simpa [empty] using this
    rw [sum_eq_zero z];omega
  by_contra! bad
  have step (B) (sub : B ⊆ P) (le : B.card ≤ r) :
      ∃ z ∈ P, total + 2*P.card*(served S W B).card ≤
        2*P.card*(served S W (insert z B)).card := by
    let T := served S W B
    have b := bad B sub le
    have a : total = ∑ i ∈ S \ T, (W i).card + ∑ i ∈ T, (W i).card :=
      (sum_sdiff (show T ⊆ S from filter_subset _ _)).symm
    have l := sum_le_card_nsmul T (fun i => (W i).card) m (fun i hi => sz i (mem_filter.mp hi).1)
    rw [smul_eq_mul] at l
    have u : total ≤ 2*∑ i ∈ S \ T, (P.filter (fun z => z ∈ W i)).card := by
      have k (i) (hi : i ∈ S \ T) : (P.filter (fun z => z ∈ W i)).card = (W i).card := by
        rw [filter_mem_eq_inter,inter_eq_right.mpr (inc i (mem_sdiff.mp hi).1)]
      rw [sum_congr rfl k]
      change 2*m*T.card < total at b
      nlinarith
    obtain ⟨z,hz,e⟩ := Greedy.incidence (S \ T) P (fun i z => z ∈ W i) (m:=total)
      (n:=2*P.card) (nonempty_iff_ne_empty.mpr empty) (by linarith [Nat.mul_le_mul_left P.card u])
    let Y := (S \ T).filter fun i => z ∈ W i
    have k : Y ∪ T ⊆ served S W (insert z B) := by
      intro i hi
      rcases mem_union.mp hi with w|w
      · obtain ⟨b,a⟩ := mem_filter.mp w
        exact mem_filter.mpr ⟨(mem_sdiff.mp b).1,not_disjoint_iff.mpr ⟨z,a,mem_insert_self _ _⟩⟩
      obtain ⟨b,a⟩ := mem_filter.mp w
      obtain ⟨z',t',h'⟩ := not_disjoint_iff.mp a
      exact mem_filter.mpr ⟨b,not_disjoint_iff.mpr ⟨z',t',mem_insert_of_mem h'⟩⟩
    have g := card_le_card k
    rw [card_union_of_disjoint (show Disjoint Y T from disjoint_left.mpr
      fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).2)] at g
    refine ⟨z,hz,?_⟩
    exact (Nat.add_le_add_right e _).trans ((Nat.mul_add _ _ _).ge.trans (Nat.mul_le_mul_left _ g))
  have it (j) (hj : j ≤ r) :
      ∃ B ⊆ P, B.card ≤ j ∧ j*total ≤ 2*P.card*(served S W B).card := by
    induction j with
    | zero => exact ⟨∅,empty_subset _,by simp,by simp⟩
    | succ j ih =>
      obtain ⟨B,k,b,l⟩ := ih (by omega)
      obtain ⟨z,h,e⟩ := step B k (by omega)
      exact ⟨insert z B,insert_subset h k,(card_insert_le _ _).trans (by omega),by rw [Nat.succ_mul];omega⟩
  obtain ⟨B,k,b,l⟩ := it r le_rfl
  have t := bad B k b
  have rp : 0 < r := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at room
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
    omega
  change 2*m*_ < total at t
  linarith only [l,Nat.mul_lt_mul_of_pos_left t rp,Nat.mul_le_mul_right (2*(served S W B).card) room]
end Sampling
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Sampling.columns
#print axioms Green27.Repair.Rectangle.Sampling.stage

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Sampling
variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
theorem two_sided (S : Finset I) (U : Finset J) (A : Finset K)
    (P : I → Finset J) (f : I → J → K)
    (c₁ c₂ : ℝ) (p : 0 < c₁) (q : 0 < c₂) (ne : U.Nonempty)
    (many : c₁*U.card ≤ (S.card:ℝ)) (valid : ∀ i ∈ S, P i ⊆ U)
    (rich : ∀ i ∈ S, c₂*U.card ≤ ((P i).card:ℝ))
    (pool : ∀ i ∈ S, ∀ j ∈ P i, f i j ∈ A) :
    (∃ i ∈ S, ∃ W ⊆ A, (W.card:ℝ) ≤ Real.sqrt U.card ∧
      c₂*U.card/2 ≤ ((P i).filter (fun j => f i j ∈ W)).card) ∨
    ∃ T ⊆ U, ∃ W ⊆ A, (T.card:ℝ)+W.card ≤ 2*(U.card+(A.card:ℝ))/Real.sqrt U.card ∧
      c₁*c₂*U.card/4 ≤ ((served S (marks P f T) W).card:ℝ) := by
  let s := (U.card:ℝ)
  let m := ⌊Real.sqrt s⌋₊
  have n : (1:ℝ) ≤ s := by unfold s;exact_mod_cast card_pos.mpr ne
  have t := Real.one_le_sqrt.mpr n
  have ml : (m:ℝ) ≤ Real.sqrt s := Nat.floor_le (Real.sqrt_nonneg _)
  have mp : 0 < m := Nat.le_floor (by simpa using t)
  have m' : 0 < (m:ℝ) := by positivity
  have sqrt : Real.sqrt s ≤ 2*m := by
    have a : (1:ℝ) ≤ m := by exact_mod_cast mp
    unfold m at *;linarith [Nat.lt_floor_add_one (Real.sqrt s)]
  by_cases e : ∃ i ∈ S, ∃ W ⊆ A, (W.card:ℝ) ≤ Real.sqrt U.card ∧
      c₂*U.card/2 ≤ ((P i).filter (fun j => f i j ∈ W)).card
  · exact Or.inl e
  push Not at e
  have wide (i) (hi : i ∈ S) (W : Finset K) (w : W.card ≤ m) :
      c₂/2*U.card ≤ ((U.filter (fun j => j ∈ P i ∧ f i j ∉ W)).card:ℝ) := by
    have l := e i hi (A ∩ W) inter_subset_left
      ((Nat.cast_le.mpr (card_le_card inter_subset_right)).trans ((Nat.cast_le.mpr w).trans ml))
    have k : (P i).filter (fun j => f i j ∈ A ∩ W) = (P i).filter (fun j => f i j ∈ W) :=
      filter_congr (fun j hj => by simp [pool i hi j hj])
    rw [k] at l
    have b : (P i).filter (fun j => f i j ∉ W) ⊆ U.filter (fun j => j ∈ P i ∧ f i j ∉ W) :=
      fun j hj => mem_filter.mpr ⟨valid i hi (mem_filter.mp hj).1,mem_filter.mp hj⟩
    have a := card_filter_add_card_filter_not (s:=P i) (fun j => f i j ∈ W)
    have g := congrArg (Nat.cast : ℕ → ℝ) a
    rw [Nat.cast_add] at g
    exact le_trans (by linarith only [g,l,rich i hi]) (Nat.cast_le.mpr (card_le_card b))
  obtain ⟨T,sub,hT,val⟩ := columns S U ne P f m _ (by linarith) wide
  let r := ⌈(A.card:ℝ)/m⌉₊
  have rm : A.card ≤ r*m := by exact_mod_cast ((div_le_iff₀ m').mp (Nat.le_ceil ((A.card:ℝ)/m)))
  have cap (i) (_ : i ∈ S) := (card_image_le (f:=f i) (s:=P i ∩ T)).trans
    ((card_le_card inter_subset_right).trans hT)
  have inc (i) (hi : i ∈ S) : marks P f T i ⊆ A := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    exact pool i hi j (mem_inter.mp hj).1
  obtain ⟨W,sW,w,score⟩ := stage S A _ m r inc cap rm mp
  refine Or.inr ⟨T,sub,W,sW,?_,?_⟩
  · have rp : ((W.card:ℝ)-1)*m ≤ A.card := by
      rw [← le_div_iff₀ m']
      have v := (Nat.cast_le (α:=ℝ)).mpr w
      unfold r at v
      linarith [Nat.ceil_lt_add_one (show 0 ≤ (A.card:ℝ)/m by positivity)]
    have a := (Nat.cast_le.mpr hT).trans ml
    change (T.card:ℝ)+W.card ≤ 2*(s+A.card)/Real.sqrt s
    rw [le_div_iff₀ (by linarith)]
    have z : Real.sqrt s ≤ s := by nlinarith [Real.sq_sqrt (show 0 ≤ s by linarith)]
    by_cases e : W.card=0
    · rw [e,Nat.cast_zero];nlinarith [Real.sq_sqrt (show 0 ≤ s by linarith),Nat.cast_nonneg A.card (α:=ℝ)]
    have v : (1:ℝ) ≤ W.card := by exact_mod_cast (by omega : 1 ≤ W.card)
    nlinarith [Real.sq_sqrt (show 0 ≤ s by linarith)]
  have sc := (Nat.cast_le (α:=ℝ)).mpr score
  rw [Nat.cast_sum,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at sc
  apply le_of_mul_le_mul_left _ m'
  linarith only [val,sc,mul_le_mul_of_nonneg_left many (show 0 ≤ (m:ℝ)*c₂ by positivity)]
end Sampling
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Sampling.two_sided
