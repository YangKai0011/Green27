import Green27.LayerScale

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace RandomLift
abbrev Bit := Bool × Bool
variable {X Y : Type} [Fintype X] [DecidableEq X] [DecidableEq Y]
theorem disjoint_subfamily (T : Finset Y) (J : Y → Finset X)
    (cap : ∀ y ∈ T, (T.filter fun z => ¬Disjoint (J y) (J z)).card ≤ 3)
    (ne : ∀ y ∈ T, (J y).Nonempty) :
    ∃ U ⊆ T, T.card ≤ 3*U.card ∧ ∀ y ∈ U, ∀ z ∈ U, y ≠ z → Disjoint (J y) (J z) := by
  let P (U : Finset Y) := ∀ y ∈ U, ∀ z ∈ U, y ≠ z → Disjoint (J y) (J z)
  let M := T.powerset.filter P
  have n : ∅ ∈ M := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [P]⟩
  obtain ⟨U,u,b⟩ := M.exists_max_image Finset.card ⟨_,n⟩
  obtain ⟨s,t⟩ := mem_filter.mp u
  have sub := mem_powerset.mp s
  let L (y) := T.filter fun z => ¬Disjoint (J y) (J z)
  have v : T ⊆ U.biUnion L := by
    intro y hy
    by_contra e
    have h (z) (hz : z ∈ U) : Disjoint (J z) (J y) := by
      by_contra m
      exact e (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hy,m⟩⟩)
    have i : y ∉ U := fun l => (ne y hy).ne_empty (disjoint_self.mp (h y l))
    have r : insert y U ∈ M := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hy sub),?_⟩
      intro a ha d hd w
      rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hd with rfl|hd'
      · exact (w rfl).elim
      · exact (h d hd').symm
      · exact h _ ha'
      exact t _ ha' _ hd' w
    have g := b _ r
    rw [card_insert_of_notMem i] at g
    omega
  refine ⟨U,sub,(card_le_card v).trans (card_biUnion_le.trans ?_),t⟩
  simpa only [sum_const,smul_eq_mul,mul_comm] using sum_le_sum (s:=U) (fun y m => cap y (sub m))

def score (P : Y → (X → Bit) → Prop) (T : Finset Y) (s : X → Bit) :=
  ((1:ℝ)/2)^((T.filter fun y => P y s).card)

theorem one_step (P : (X → Bit) → Prop) (J : Finset X) (small : J.card ≤ 3)
    (w : (X → Bit) → ℝ) (pos : ∀ s, 0 ≤ w s)
    (change : ∀ s, ∃ t, P t ∧ w t=w s ∧ ∀ i, i ∉ J → t i=s i) :
    ∑ s, (if P s then (1:ℝ)/2 else 1)*w s ≤ (127/128)*∑ s, w s := by
  choose f h k e using change
  let g (s : X → Bit) := (f s,fun i : J => s i.val)
  have inj : Function.Injective g := by
    intro s t a
    funext i
    by_cases b : i ∈ J
    · exact congrFun (congrArg Prod.snd a) ⟨i,b⟩
    exact (e s i b).symm.trans ((congrFun (congrArg Prod.fst a) i).trans (e t i b))
  let F (p : (X → Bit) × (J → Bit)) := if P p.1 then w p.1 else 0
  have l : (∑ s, w s) ≤ ∑ p, F p := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=F) (subset_univ (univ.image g))
      (fun p _ _ => by unfold F;split;exact pos _;exact le_rfl))
    rw [sum_image inj.injOn]
    exact sum_le_sum fun s _ => by simp [g,F,h,k]
  rw [Fintype.sum_prod_type] at l
  have a : (Fintype.card (J → Bit):ℝ) ≤ 64 := by
    rw [Fintype.card_fun,Fintype.card_coe]
    exact_mod_cast (by simpa [Bit] using Nat.pow_le_pow_right (by norm_num : 0 < 4) small :
      Fintype.card Bit ^ J.card ≤ 64)
  let z := fun s => if P s then w s else 0
  have nn (s) : 0 ≤ z s := by unfold z;split;exact pos _;exact le_rfl
  have b : (∑ s, w s) ≤ 64*∑ s, z s := by
    rw [mul_sum]
    refine l.trans (sum_le_sum fun s _ => ?_)
    change (∑ _i : J → Bit, z s) ≤ _
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right a (nn _)
  have u (s) : (if P s then (1:ℝ)/2 else 1)*w s = w s - z s/2 := by
    unfold z;split <;> ring
  simp only [u,sum_sub_distrib,← sum_div]
  linarith only [b]
end RandomLift
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.RandomLift.disjoint_subfamily
#print axioms Green27.Repair.Robust.RandomLift.one_step

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe Geometry System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Robust
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace RandomLift
variable {X Y : Type} [Fintype X] [DecidableEq X] [DecidableEq Y]
structure Trials (base : X) (T : Finset Y) (P : Y → (X → Bit) → Prop) (J : Y → Finset X) : Prop where
  small : ∀ y ∈ T, (J y).card ≤ 3
  dis : ∀ y ∈ T, ∀ z ∈ T, y ≠ z → Disjoint (J y) (J z)
  away : ∀ y ∈ T, base ∉ J y
  localP : ∀ y ∈ T, ∀ s t : X → Bit, s base=t base → (∀ i ∈ J y, s i=t i) → (P y s ↔ P y t)
  feasible : ∀ y ∈ T, ∀ s : X → Bit, ∃ t, P y t ∧ ∀ i, i ∉ J y → t i=s i

theorem exponential {base : X} {T : Finset Y} {P : Y → (X → Bit) → Prop} {J : Y → Finset X}
    (h : Trials base T P J) (S : Finset Y) (sub : S ⊆ T) :
    ∑ s, score P S s ≤ (127/128:ℝ)^S.card * Fintype.card (X → Bit) := by
  induction S using Finset.induction_on with
  | empty => simp [score]
  | @insert y S ny ih =>
    have hy := sub (mem_insert_self _ _)
    have u : S ⊆ T := (subset_insert _ _).trans sub
    have eq (s) : score P (insert y S) s =
        (if P y s then (1:ℝ)/2 else 1)*score P S s := by
      unfold score
      by_cases a : P y s
      · rw [filter_insert,if_pos a,card_insert_of_notMem
          (fun m => ny (mem_filter.mp m).1),pow_succ',if_pos a]
      simp [filter_insert,a]
    simp_rw [eq]
    rw [card_insert_of_notMem ny,pow_succ',mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih u) (by norm_num))
    apply one_step _ (J y) (h.small _ hy) _ (by intro s;unfold score;positivity)
    intro s
    obtain ⟨t,a,b⟩ := h.feasible y hy s
    refine ⟨t,a,?_,b⟩
    unfold score
    rw [filter_congr (show ∀ z ∈ S, P z t ↔ P z s from fun z hz =>
      h.localP z (u hz) t s (b _ (h.away _ hy))
        (fun i m => b _ (disjoint_left.mp (h.dis z (u hz) y hy (by rintro rfl;contradiction)) m)))]

theorem failures {base : X} {T : Finset Y} {P : Y → (X → Bit) → Prop} {J : Y → Finset X}
    (h : Trials base T P J) {U : Finset Y} (sub : T ⊆ U) (size : U.card ≤ 3*T.card) :
    (↑(univ.filter (fun s => 384*(U.filter (fun y => P y s)).card < U.card)).card:ℝ) ≤
      Real.exp (-(U.card:ℝ)/5000) * Fintype.card (X → Bit) := by
  let F := fun s => 384*(U.filter (fun y => P y s)).card < U.card
  have log2 : Real.log 2 ≤ 5/6 := by
    have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4/3)
    have b := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/2)
    rw [show (2:ℝ)=4/3*(3/2) by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have l (s) : (if F s then (1:ℝ) else 0) ≤ Real.exp (U.card/420)*score P T s := by
    unfold score
    split
    · rename_i e
      have k := card_le_card (filter_subset_filter (fun y => P y s) sub)
      have b : 384*((T.filter fun y => P y s).card:ℝ) ≤ U.card := by
        exact_mod_cast (Nat.mul_le_mul_left 384 k).trans (le_of_lt e)
      rw [← Real.exp_log (by norm_num : (0:ℝ)<1/2),← Real.exp_nat_mul,
        ← Real.exp_add,Real.one_le_exp_iff,one_div,Real.log_inv]
      linarith only [b,mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg (T.filter fun y => P y s).card (α:=ℝ)),
        Nat.cast_nonneg U.card (α:=ℝ)]
    positivity
  have z := sum_le_sum (s:=univ) fun s _ => l s
  rw [← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at z
  refine z.trans ((mul_le_mul_of_nonneg_left (exponential h T Subset.rfl)
    (Real.exp_pos _).le).trans ?_)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Real.exp_log (by norm_num : (0:ℝ)<127/128),← Real.exp_nat_mul,← Real.exp_add,
    Real.exp_le_exp]
  have e := Real.log_le_sub_one_of_pos (show (0:ℝ)<127/128 by norm_num)
  have d : (U.card:ℝ) ≤ 3*T.card := by exact_mod_cast size
  linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg T.card (α:=ℝ)),d,
    Nat.cast_nonneg T.card (α:=ℝ)]
end RandomLift
end Robust
end
end Green27.Repair
#print axioms Green27.Repair.Robust.RandomLift.exponential
#print axioms Green27.Repair.Robust.RandomLift.failures
