/-
Green 27 and the random repair tree theorem.
Lean 4.32.0-rc1. Mathlib 1082fe00c1d9aef84df818af79102460ba04ff85.

The proved endpoints are Green27.Checked.minimum and Green27.Repair.repair_tree.
Green27.Repair.Additive.GrowthTarget is a statement, not a proof.
The additive applications are outside this certificate.
Only mathlib imports are required.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic

set_option maxHeartbeats 1500000

/- 1. Green27.SparseScale -/
section

namespace Green27.Sparse
open Finset

noncomputable section
def gap : ℝ := 1 / 10000000000000000
def beta : ℝ := 1 / 1000000000000
def alpha : ℝ := 1 / 100000000000
def xi : ℝ := 1 / 1000000000000000

/-- The slack is one tenth of the smallest exponent saving in the
paper. The lower bound on n can be extremely large. -/
structure Scale (n : ℕ) : Prop where
  big : 2 ≤ n
  huge : (10:ℝ)^20 ≤ (n:ℝ)^gap

def Cost (n : ℕ) (x a : ℝ) : Prop := 0 ≤ x ∧ x ≤ (n:ℝ)^a

variable {n : ℕ} {x y a b : ℝ}

theorem Scale.huge_for (C : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Scale n ∧ C ≤ (n:ℝ)^gap := by
  let B := max ((10:ℝ)^20) C
  have bg : 0 < gap := by norm_num [gap]
  have bp : 0 < B := lt_of_lt_of_le (by norm_num : (0:ℝ)<10^20) (le_max_left _ _)
  obtain ⟨N,hN⟩ := exists_nat_gt (B^gap⁻¹)
  refine ⟨N+2,fun n hn => ?_⟩
  have start : B^gap⁻¹ ≤ (n:ℝ) := hN.le.trans (by exact_mod_cast (by omega : N ≤ n))
  have high := Real.rpow_le_rpow (Real.rpow_nonneg bp.le _) start bg.le
  rw [← Real.rpow_mul bp.le,inv_mul_cancel₀ bg.ne',Real.rpow_one] at high
  exact ⟨⟨by omega,(le_max_left _ _).trans high⟩,(le_max_right _ _).trans high⟩

theorem Scale.lt (s : Scale n) : (1:ℝ) < n := by exact_mod_cast (show 1 < n from s.big)
theorem Scale.pos (s : Scale n) : (0:ℝ)<n := lt_trans zero_lt_one s.lt
theorem Scale.const (s : Scale n) (hp : 0 ≤ x) (h : x ≤ 10^20) :
    Cost n x gap := ⟨hp,h.trans s.huge⟩
theorem Scale.npow (s : Scale n) (b : ℝ) : Cost n ((n:ℝ)^b) b :=
  ⟨Real.rpow_nonneg s.pos.le b,le_rfl⟩
theorem Cost.up (h : Cost n x a) (s : Scale n) (le : a ≤ b) : Cost n x b :=
  ⟨h.1,h.2.trans (Real.rpow_le_rpow_of_exponent_le s.lt.le le)⟩
theorem Cost.prod (h : Cost n x a) (g : Cost n y b) (s : Scale n) : Cost n (x*y) (a+b) :=
  ⟨mul_nonneg h.1 g.1,by
    rw [Real.rpow_add s.pos]
    exact mul_le_mul h.2 g.2 g.1 (Real.rpow_nonneg s.pos.le _)⟩
theorem Cost.times (h : Cost n x a) (m : ℕ) (s : Scale n) : Cost n (x^m) (a*m) :=
  ⟨pow_nonneg h.1 m,by
    rw [Real.rpow_mul_natCast s.pos.le]
    exact pow_le_pow_left₀ h.1 h.2 _⟩
theorem Cost.sum (h : Cost n x a) (g : Cost n y b) (s : Scale n)
    {d : ℝ} (e₁ : a+gap ≤ d) (e₂ : b+gap ≤ d) : Cost n (x+y) d := by
  refine ⟨add_nonneg h.1 g.1,?_⟩
  have h2 := s.const (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have l := ((h.prod h2 s).up s e₁).2
  have r := ((g.prod h2 s).up s e₂).2
  linarith
theorem Cost.over {z : ℝ} (h : Cost n x a) (s : Scale n) (hz : (n:ℝ)^b ≤ z) :
    Cost n (x/z) (a-b) := by
  have hpos := Real.rpow_pos_of_pos s.pos b
  refine ⟨div_nonneg h.1 (hpos.le.trans hz),?_⟩
  rw [Real.rpow_sub s.pos]
  exact div_le_div₀ (Real.rpow_nonneg s.pos.le _) h.2 hpos hz

theorem Scale.log_cost (s : Scale n) : Cost n (Real.log (n:ℝ)) (2*gap) := by
  have hp : 0 < gap := by norm_num [gap]
  refine ⟨Real.log_nonneg s.lt.le,?_⟩
  have b := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos s.pos gap)
  rw [Real.log_rpow s.pos] at b
  have cert : Cost n (1/gap) gap := s.const (by norm_num [gap]) (by norm_num [gap])
  have h := (cert.prod (s.npow gap) s).2
  rw [two_mul]
  apply le_trans _ h
  rw [one_div, le_inv_mul_iff₀ hp]
  linarith

def up (n : ℕ) (a : ℝ) := ⌈(n:ℝ)^a⌉₊

theorem Scale.round (s : Scale n) (ha : 0 ≤ a) :
    0 < up n a ∧ (n:ℝ)^a ≤ (up n a:ℝ) ∧ Cost n (up n a) (a+gap) := by
  have low : (n:ℝ)^a ≤ (up n a:ℝ) := Nat.le_ceil _
  have pos : (0:ℝ) < up n a := lt_of_lt_of_le (Real.rpow_pos_of_pos s.pos _) low
  refine ⟨by exact_mod_cast pos,low,pos.le,?_⟩
  have le := Real.one_le_rpow s.lt.le ha
  have higher : (up n a:ℝ) < (n:ℝ)^a+1 := Nat.ceil_lt_add_one (Real.rpow_nonneg s.pos.le _)
  have c := ((s.npow a).prod (s.const (by norm_num : (0:ℝ) ≤ 2) (by norm_num)) s).2
  exact le_trans (by linarith) c

end
#print axioms Scale.huge_for
#print axioms Scale.log_cost

noncomputable section
variable {n : ℕ}
def rounds (n : ℕ) := up n (4*gap)
theorem rounds_cost (s : Scale n) : Cost n (rounds n) (5*gap) :=
  (s.round (a:=4*gap) (by norm_num [gap])).2.2.up s (by norm_num [gap])

theorem geom_round {h : ℕ} (hn : 0 < n) (hlog : 24*Real.log n < (h:ℝ)) :
    n*23^h < 24^h := by
  have i := Real.log_le_sub_one_of_pos (show (0:ℝ)<23/24 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at i
  have hstep : Real.log (n:ℝ) + h*Real.log 23 < (h:ℝ)*Real.log 24 := by
    linarith only [hlog, mul_le_mul_of_nonneg_left i (Nat.cast_nonneg h : (0:ℝ) ≤ _)]
  have e : (n:ℝ)*23^h < 24^h := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    exact hstep
  exact_mod_cast e

theorem round_drop (s : Scale n) : n*23^(rounds n) < 24^(rounds n) := by
  apply geom_round (lt_of_lt_of_le (by decide : 0 < 2) s.big)
  have e := (s.const (by norm_num : (0:ℝ)≤24) (by norm_num)).prod s.log_cost s
  apply lt_of_le_of_lt e.2
  exact lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt s.lt
    (show gap + 2*gap < 4*gap by norm_num [gap])) (Nat.le_ceil _)

end
#print axioms round_drop
#print axioms rounds_cost

end Green27.Sparse

end

/- 2. Green27.Basic -/
section

/-!
Foundational statements for the supplied paper. Unordered pairs are represented
by equality up to permutation; in particular diagonal pairs are not excluded.
No assertion in this file assumes either main theorem of the paper.
-/
namespace Green27

def SamePair {G : Type*} (a b c d : G) : Prop :=
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

theorem samePair_refl {G : Type*} (a b : G) : SamePair a b a b :=
  Or.inl ⟨rfl, rfl⟩

theorem samePair_symm {G : Type*} {a b c d : G}
    (h : SamePair a b c d) : SamePair c d a b := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact samePair_refl _ _
  · exact Or.inr ⟨rfl, rfl⟩

theorem samePair_trans {G : Type*} {a b c d e f : G}
    (h : SamePair a b c d) (k : SamePair c d e f) : SamePair a b e f := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [SamePair]

section Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def Repairs (A : Finset G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∃ c ∈ A, ∃ d ∈ A,
    a + b = c + d ∧ ¬ SamePair a b c d

def NoUniqueSums (A : Finset G) : Prop := 2 ≤ A.card ∧ Repairs A

def MinimalNUS (A : Finset G) : Prop :=
  NoUniqueSums A ∧ ∀ B ⊆ A, NoUniqueSums B → A ⊆ B

theorem repairs_card_two {A : Finset G} (hne : A.Nonempty)
    (h : Repairs A) : 2 ≤ A.card := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨c, hc, d, hd, _, hdiff⟩ := h a ha a ha
  by_contra hcard
  have hle : A.card ≤ 1 := by omega
  have hsub := Finset.card_le_one.mp hle
  have hac : a = c := hsub a ha c hc
  have had : a = d := hsub a ha d hd
  exact hdiff (Or.inl ⟨hac, had⟩)

theorem nus_nonempty {A : Finset G} (h : NoUniqueSums A) : A.Nonempty :=
  Finset.card_pos.mp (by have := h.1; omega)

theorem exists_minimal_nus {A : Finset G} (hA : NoUniqueSums A) :
    ∃ B ⊆ A, MinimalNUS B := by
  classical
  let candidates := A.powerset.filter NoUniqueSums
  have hne : candidates.Nonempty := by
    refine ⟨A, ?_⟩
    simp [candidates, hA]
  obtain ⟨B, hB, hmin⟩ := candidates.exists_min_image Finset.card hne
  have hBA : B ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
  have hBN : NoUniqueSums B := (Finset.mem_filter.mp hB).2
  refine ⟨B, hBA, hBN, ?_⟩
  intro C hCB hCN
  have hC : C ∈ candidates := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hCB.trans hBA), hCN⟩
  have heq : C = B := Finset.eq_of_subset_of_card_le hCB (hmin C hC)
  exact heq ▸ Finset.Subset.refl B

def PreservesCollisions (A : Finset G) (f : G → ℚ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a + b = c + d → f a + f b = f c + f d

/-- The maximum-level argument underlying the rational-kernel part of Lemma 2.1. -/
theorem minimal_collision_map_constant {A : Finset G} (hA : MinimalNUS A)
    {f : G → ℚ} (hf : PreservesCollisions A f) :
    ∃ q : ℚ, ∀ a ∈ A, f a = q := by
  classical
  obtain ⟨a₀, ha₀, hmax⟩ := A.exists_max_image f (nus_nonempty hA.1)
  let B := A.filter (fun a => f a = f a₀)
  have hBA : B ⊆ A := Finset.filter_subset _ _
  have hBne : B.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, rfl⟩⟩
  have hBR : Repairs B := by
    intro a ha b hb
    obtain ⟨haA, hfa⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbA, hfb⟩ := Finset.mem_filter.mp hb
    obtain ⟨c, hc, d, hd, hsum, hdiff⟩ := hA.1.2 a haA b hbA
    have hfsum := hf a haA b hbA c hc d hd hsum
    have hfc := hmax c hc
    have hfd := hmax d hd
    have heqc : f c = f a₀ := by linarith
    have heqd : f d = f a₀ := by linarith
    exact ⟨c, Finset.mem_filter.mpr ⟨hc, heqc⟩,
      d, Finset.mem_filter.mpr ⟨hd, heqd⟩, hsum, hdiff⟩
  have hBN : NoUniqueSums B := ⟨repairs_card_two hBne hBR, hBR⟩
  have hAB := hA.2 B hBA hBN
  exact ⟨f a₀, fun a ha => (Finset.mem_filter.mp (hAB ha)).2⟩

def Sumset (A : Finset G) : Finset G :=
  A.biUnion fun a => A.image fun b => a + b

@[simp] theorem mem_sumset {A : Finset G} {x : G} :
    x ∈ Sumset A ↔ ∃ a ∈ A, ∃ b ∈ A, a + b = x := by
  constructor
  · intro h
    obtain ⟨a, ha, hx⟩ := Finset.mem_biUnion.mp h
    obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp hx
    exact ⟨a, ha, b, hb, heq⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩

theorem add_mem_sumset {A : Finset G} {a b : G} (ha : a ∈ A) (hb : b ∈ A) :
    a + b ∈ Sumset A := mem_sumset.mpr ⟨a, ha, b, hb, rfl⟩

theorem sumset_nonempty {A : Finset G} (h : A.Nonempty) : (Sumset A).Nonempty := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a + a, add_mem_sumset ha ha⟩

end Additive
end Green27

#print axioms Green27.exists_minimal_nus
#print axioms Green27.minimal_collision_map_constant

end

/- 3. Green27.SparseHit -/
section

namespace Green27.Sparse
open Finset

namespace Selection

variable {V I : Type*} [DecidableEq V] [Fintype V] {q : ℕ}

open scoped Classical
noncomputable def misses (k : Fin q) (S : Finset (Finset V)) :
    Finset (V → Fin q) :=
  univ.filter fun f => ∀ s ∈ S, ¬ ∀ x ∈ s, f x = k

@[simp] theorem miss_iff {k : Fin q} {S : Finset (Finset V)} {f : V → Fin q} :
    f ∈ misses k S ↔ ∀ s ∈ S, ¬ ∀ x ∈ s, f x = k := by simp [misses]

theorem erase_step (k : Fin q) (S : Finset (Finset V)) (s : Finset V)
    (dis : ∀ t ∈ S, Disjoint s t) :
    (misses k S).card ≤ q^s.card*((misses k S).card - (misses k (insert s S)).card) := by
  classical
  let f (a : V → Fin q) := fun x => if x ∈ s then k else a x
  have keeps (a : V → Fin q) (ha : a ∈ misses k S) :
      f a ∈ misses k S \ misses k (insert s S) := by
    apply mem_sdiff.mpr
    constructor
    · apply miss_iff.mpr
      intro t ht wrong
      apply miss_iff.mp ha t ht
      intro x hx
      have n : x ∉ s := fun h => disjoint_left.mp (dis t ht) h hx
      simpa [f,n] using wrong x hx
    · intro h
      exact miss_iff.mp h _ (mem_insert_self _ _) (fun x hx => by simp [f,hx])
  have sub : misses k (insert s S) ⊆ misses k S := by
    intro a ha
    exact miss_iff.mpr fun t ht => miss_iff.mp ha _ (mem_insert_of_mem ht)
  rw [← card_sdiff_of_subset sub]
  apply card_le_mul_card_image_of_maps_to keeps
  intro a _
  let key (b : V → Fin q) := fun x : s => b x.val
  rw [show q^s.card = (univ : Finset (s → Fin q)).card by simp [Fintype.card_fun]]
  apply card_le_card_of_injOn key (fun _ _ => mem_univ _)
  intro b hb c hc he
  obtain ⟨_,hb'⟩ := mem_filter.mp hb
  obtain ⟨_,hc'⟩ := mem_filter.mp hc
  funext x
  by_cases hx : x ∈ s
  · exact congrFun he ⟨x,hx⟩
  · simpa [f,hx] using congrFun (hb'.trans hc'.symm) x

theorem prob_step (k : Fin q) (S : Finset (Finset V)) (s : Finset V)
    (dis : ∀ t ∈ S, Disjoint s t) {b : ℕ} (lim : s.card ≤ b) :
    ((misses k (insert s S)).card : ℝ) ≤
      Real.exp (-(1 / (q:ℝ)^b)) * (misses k S).card := by
  have hq : 0 < q := k.pos
  have sub : misses k (insert s S) ⊆ misses k S := by
    intro a ha
    exact miss_iff.mpr fun t ht => miss_iff.mp ha _ (mem_insert_of_mem ht)
  have h := (erase_step k S s dis).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq lim))
  have e : ((misses k S).card:ℝ) ≤ (q:ℝ)^b *
      ((misses k S).card - ((misses k (insert s S)).card:ℝ)) := by
    rw [← Nat.cast_sub (card_le_card sub)]
    exact_mod_cast h
  have qpos : 0 < (q:ℝ)^b := by positivity
  have dec := (div_le_iff₀ qpos).mpr (by rwa [mul_comm] at e :
    ((misses k S).card:ℝ) ≤ ((misses k S).card - ((misses k (insert s S)).card:ℝ)) * (q:ℝ)^b)
  have bnd := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(1 / (q:ℝ)^b)))
    (Nat.cast_nonneg (misses k S).card : (0:ℝ) ≤ _)
  rw [div_eq_mul_inv] at dec
  rw [one_div] at bnd ⊢
  linarith

theorem all_miss (k : Fin q) (S : Finset (Finset V))
    (dis : Set.PairwiseDisjoint (↑S : Set (Finset V)) id) {b : ℕ} (lim : ∀ s ∈ S, s.card ≤ b) :
    ((misses k S).card : ℝ) ≤
      Real.exp (-(S.card:ℝ)/(q:ℝ)^b) * (Fintype.card (V → Fin q) : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [misses]
  | @insert s S hs ih =>
    have sm : ∀ t ∈ S, Disjoint s t := fun t ht =>
      dis (mem_insert_self _ _) (mem_insert_of_mem ht) (by rintro rfl; contradiction)
    have h' := ih (fun i hi j hj ne => dis (mem_insert_of_mem hi) (mem_insert_of_mem hj) ne)
      (fun t ht => lim _ (mem_insert_of_mem ht))
    refine (prob_step k S s sm (lim s (mem_insert_self _ _))).trans
      ((mul_le_mul_of_nonneg_left h' (Real.exp_pos _).le).trans ?_)
    rw [← mul_assoc, ← Real.exp_add, card_insert_of_notMem hs, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by congr 2; ring)

end Selection

namespace Selection
variable {V I : Type*} [DecidableEq V] [Fintype V] {q : ℕ}

theorem small_class (C : Finset V) (f : V → Fin q) (pos : 0 < q) :
    ∃ k : Fin q, q*(C.filter (fun x => f x = k)).card ≤ C.card := by
  obtain ⟨k,_,h⟩ := (univ : Finset (Fin q)).exists_min_image
    (fun k => (C.filter (fun x => f x = k)).card) ⟨⟨0,pos⟩,mem_univ _⟩
  have tot := card_eq_sum_card_fiberwise (s:=C) (t:=(univ : Finset (Fin q))) (f:=f)
    (fun _ _ => mem_univ _)
  refine ⟨k,?_⟩
  have h1 := sum_le_sum (s:=(univ : Finset (Fin q)))
    (f:=fun _ => (C.filter (fun x => f x = k)).card)
    (g:=fun a => (C.filter (fun x => f x = a)).card) h
  simpa using h1.trans_eq tot.symm

/-- One small sample simultaneously contains a complete set from each
of the given packings. All probabilities are ratios of finite counts. -/
theorem hit (C : Finset V) (I₀ : Finset I) (P : I → Finset (Finset V))
    {r b : ℕ} (pos : 0 < q)
    (size : ∀ i ∈ I₀, r ≤ (P i).card)
    (dis : ∀ i ∈ I₀, Set.PairwiseDisjoint (↑(P i) : Set (Finset V)) id)
    (lim : ∀ i ∈ I₀, ∀ s ∈ P i, s.card ≤ b ∧ s ⊆ C)
    (room : (I₀.card:ℝ)*q < Real.exp ((r:ℝ)/(q:ℝ)^b)) :
    ∃ B : Finset V, B ⊆ C ∧ q*B.card ≤ C.card ∧ ∀ i ∈ I₀, ∃ s ∈ P i, s ⊆ B := by
  classical
  let W := I₀ ×ˢ (univ : Finset (Fin q))
  let bad := fun w : I × Fin q => misses w.2 (P w.1)
  let n := Fintype.card (V → Fin q)
  have hn : 0 < (n:ℝ) := by
    haveI : Nonempty (V → Fin q) := ⟨fun _ => ⟨0,pos⟩⟩
    exact_mod_cast Fintype.card_pos
  have bd : ∀ w ∈ W, ((bad w).card:ℝ) ≤ Real.exp (-(r:ℝ)/(q:ℝ)^b)*n := by
    intro w hw
    have hi := (mem_product.mp hw).1
    refine (all_miss w.2 (P w.1) (dis _ hi) (fun s hs => (lim _ hi _ hs).1)).trans ?_
    apply mul_le_mul_of_nonneg_right _ hn.le
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (neg_le_neg (by exact_mod_cast size w.1 hi)) (by positivity)
  have rare : (W.biUnion bad).card < (univ : Finset (V → Fin q)).card := by
    have h0 : ((W.biUnion bad).card:ℝ) ≤ ∑ w ∈ W, ((bad w).card:ℝ) := by
      exact_mod_cast (card_biUnion_le (s:=W) (t:=bad))
    have ht := h0.trans (sum_le_sum bd)
    have hw : (W.card:ℝ) = (I₀.card:ℝ) * q := by simp [W]
    rw [sum_const,nsmul_eq_mul,hw, ← mul_assoc, neg_div, Real.exp_neg, ← div_eq_mul_inv] at ht
    have total := (div_lt_one (Real.exp_pos _)).mpr room
    have ans := ht.trans_lt (mul_lt_mul_of_pos_right total hn)
    rw [one_mul] at ans
    rw [card_univ]
    exact_mod_cast ans
  obtain ⟨f,_,good⟩ := exists_mem_notMem_of_card_lt_card rare
  obtain ⟨k,small⟩ := small_class C f pos
  refine ⟨_,filter_subset _ _, small,?_⟩
  intro i hi
  have hmiss : f ∉ misses k (P i) := fun h =>
    good (mem_biUnion.mpr ⟨(i,k),mem_product.mpr ⟨hi,mem_univ _⟩,h⟩)
  rw [miss_iff] at hmiss
  push Not at hmiss
  obtain ⟨s,hs,h⟩ := hmiss
  exact ⟨s,hs,fun x hx => mem_filter.mpr ⟨(lim i hi s hs).2 hx,h x hx⟩⟩

end Selection
#print axioms Selection.hit

end Green27.Sparse

end

/- 4. Green27.MergedHigh -/
section

/-!
Section 3 of Green27_resolution.tex, local high-endpoint argument.
The four objects are occurrences, not necessarily distinct field values.
This checks the local implications. Construction of the pieces, the graph
and their lift bounds from a general NUS set is a separate task.
-/
namespace Green27.MergedHigh
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The two low witnesses cannot be partners. Hence every other occurrence
has a low partner. No assertion about distinct values is needed. -/
theorem four_slots (n : Fintype.card ι = 4) (mate : ι → ι)
    (inv : Function.Involutive mate) (free : ∀ i, mate i ≠ i)
    {x y : ι} (ne : x ≠ y) (apart : mate x ≠ y)
    (w : ι) (wx : w ≠ x) (wy : w ≠ y) :
    mate w = x ∨ mate w = y := by
  have rev : mate y ≠ x := by
    intro h
    exact apart (by rw [← h, inv y])
  have inj : mate x ≠ mate y := fun h => ne (inv.injective h)
  have eq : ({x, y, mate x, mate y} : Finset ι) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ, n]
    simp [ne, (free x).symm, (free y).symm, apart.symm, rev.symm, inj]
  have mem : w ∈ ({x, y, mate x, mate y} : Finset ι) := by
    rw [eq]; exact mem_univ _
  simp only [mem_insert, mem_singleton] at mem
  rcases mem with h | h | h | h
  · exact (wx h).elim
  · exact (wy h).elim
  · exact Or.inl (by rw [h, inv x])
  · exact Or.inr (by rw [h, inv y])

/-- Room for at most four output occurrences, including any output-only pieces. -/
theorem slot_budget (n : Fintype.card ι = 4) {X Y H : Finset ι}
    (xy : Disjoint X Y) (xh : Disjoint X H) (yh : Disjoint Y H) :
    X.card + Y.card + H.card ≤ 4 := by
  have both : Disjoint (X ∪ Y) H := disjoint_union_left.mpr ⟨xh,yh⟩
  rw [← card_union_of_disjoint xy, ← card_union_of_disjoint both, ← n]
  exact card_le_univ _

/-- A sum near 2M cannot be supplied modulo 1 by a sum of absolute
value at most M+2τ. This also rules out a high piece with no outputs. -/
theorem wrap_gap {τ M T S : ℝ} (ht : 0 ≤ τ) (hM : 100*τ < M)
    (cap : M ≤ 1/100) (lo : 2*M-14*τ ≤ T) (hi : T ≤ 2*M+2*τ)
    (sm : |S| ≤ M+2*τ) (cong : ∃ z : ℤ, |T-S-(z:ℝ)| ≤ τ) : False := by
  obtain ⟨z,hz⟩ := cong
  obtain ⟨l,u⟩ := abs_le.mp hz
  obtain ⟨s₁,s₂⟩ := abs_le.mp sm
  have a : (0:ℝ) < (z:ℝ) := by linarith
  have b : (z:ℝ) < 1 := by linarith
  have a' : (0:ℤ) < z := by exact_mod_cast a
  have b' : z < (1:ℤ) := by exact_mod_cast b
  omega

/-- X,Y,H are the output positions of the pieces containing x, y, and the
two high inputs together. Some positions may a priori be in none of them.
Live positions are marked by L. The cap for a live H-output is required
only when paired to a low witness from X or Y. -/
theorem merged_shape (n : Fintype.card ι = 4) (mate : ι → ι)
    (inv : Function.Involutive mate) (free : ∀ i, mate i ≠ i)
    (X Y H L : Finset ι) (low : ι → Prop) (lift : ι → ℝ)
    (xy : Disjoint X Y) (xh : Disjoint X H) (yh : Disjoint Y H)
    (nx : X.Nonempty) (ny : Y.Nonempty)
    (lx : X.card ≤ 2 → ∃ i ∈ X, low i)
    (ly : Y.card ≤ 2 → ∃ i ∈ Y, low i)
    (apart : ∀ i ∈ X, ∀ j ∈ Y, low i → low j → mate i ≠ j)
    {τ M T : ℝ} (ht : 0 ≤ τ) (hM : 100*τ < M)
    (cap : M ≤ 1/100) (lo : 2*M-14*τ ≤ T) (hi : T ≤ 2*M+2*τ)
    (cong : ∃ z : ℤ, |T - (∑ i ∈ H, lift i) - (z:ℝ)| ≤ τ)
    (dead : ∀ i ∈ H, i ∉ L → |lift i| ≤ τ)
    (near : ∀ i ∈ H, i ∈ L → mate i ∈ X ∪ Y → low (mate i) → |lift i| ≤ M+τ) :
    ∃ x y, X = {x} ∧ Y = {y} ∧ x ≠ y ∧ mate x ≠ y ∧
      H = {mate x, mate y} ∧ H ⊆ L := by
  have lim := slot_budget n xy xh yh
  have ax := card_pos.mpr nx
  have ay := card_pos.mpr ny
  have ah : H.Nonempty := by
    by_contra hn
    have he := not_nonempty_iff_eq_empty.mp hn
    apply wrap_gap ht hM cap lo hi _ cong
    rw [he, sum_empty, abs_zero]
    linarith
  have count := card_pos.mpr ah
  obtain ⟨x,hx,hxl⟩ := lx (by omega)
  obtain ⟨y,hy,hyl⟩ := ly (by omega)
  have sep := apart x hx y hy hxl hyl
  have ne : x ≠ y := fun e => disjoint_left.mp xy hx (e.symm ▸ hy)
  have cover (w : ι) (hw : w ∈ H) : mate w = x ∨ mate w = y := by
    apply four_slots n mate inv free ne sep w
    · exact fun e => disjoint_left.mp xh hx (e ▸ hw)
    · exact fun e => disjoint_left.mp yh hy (e ▸ hw)
  have sub : H ⊆ {mate x, mate y} := by
    intro w hw
    rcases cover w hw with e | e
    · exact mem_insert.mpr (Or.inl (by rw [← e, inv w]))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (by rw [← e, inv w])))
  have per (i : ι) (hi' : i ∈ H) :
      |lift i| ≤ τ + (if i ∈ L then M else 0) := by
    by_cases hl : i ∈ L
    · rw [if_pos hl, add_comm]
      apply near i hi' hl
      · rcases cover i hi' with e | e
        · rw [e]; exact mem_union_left _ hx
        · rw [e]; exact mem_union_right _ hy
      · rcases cover i hi' with e | e
        · rwa [e]
        · rwa [e]
    · rw [if_neg hl, add_zero]; exact dead i hi' hl
  have many : 2 ≤ (H ∩ L).card := by
    by_contra hsmall
    have h1 : ((H ∩ L).card:ℝ) ≤ 1 := by
      exact_mod_cast (show (H ∩ L).card ≤ 1 by omega)
    have h2 : (H.card:ℝ) ≤ 2 := by exact_mod_cast (show H.card ≤ 2 by omega)
    have bound : |∑ i ∈ H, lift i| ≤ ∑ i ∈ H, (τ + (if i ∈ L then M else 0)) :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum per)
    rw [sum_add_distrib, ← sum_filter] at bound
    have hf : H.filter (fun i => i ∈ L) = H ∩ L := by ext; simp
    rw [hf, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at bound
    apply wrap_gap ht hM cap lo hi _ cong
    linarith [mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ M),
      mul_le_mul_of_nonneg_right h2 ht]
  have subL : H ∩ L ⊆ H := fun _ h => (mem_inter.mp h).1
  have inc := card_le_card subL
  have heq : H ∩ L = H := eq_of_subset_of_card_le subL (by omega)
  have live : H ⊆ L := by
    intro i hi'
    have : i ∈ H ∩ L := by rwa [heq]
    exact (mem_inter.mp this).2
  refine ⟨x,y,?_,?_,ne,sep,?_,live⟩
  · exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hx)
      (by rw [card_singleton]; omega)).symm
  · exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hy)
      (by rw [card_singleton]; omega)).symm
  · apply eq_of_subset_of_card_le sub
    have inj : mate x ≠ mate y := fun e => ne (inv.injective e)
    simp only [card_insert_of_notMem (show mate x ∉ ({mate y} : Finset ι)
      by simpa using inj), card_singleton]
    omega

/-- The maximum argument for a matched pair of outputs. The same
subtraction is used for two whole blocks or for the two low stars.
The upper bounds are ordinary real inequalities. -/
theorem maximal_offsets {G : Type*} [AddCommGroup G] (θ : G → ℝ)
    (inj : Function.Injective θ)
    (lifts : ∀ a b c d : G, a+b=c+d →
       ∃ z : ℤ, θ a + θ b - (θ c + θ d) = (z:ℝ))
    (x y a b u v : G) (sumEq : a+b=u+v)
    (h₁ : |θ (a-x)| < 1/4) (h₂ : |θ (b-y)| < 1/4)
    (h₃ : |θ (u-x)| < 1/4) (h₄ : |θ (v-y)| < 1/4)
    (ma : θ (u-x) ≤ θ (a-x)) (mb : θ (v-y) ≤ θ (b-y)) :
    a = u ∧ b = v := by
  have subeq : (a-x)+(b-y)=(u-x)+(v-y) := by
    rw [sub_add_sub_comm, sub_add_sub_comm u, sumEq]
  obtain ⟨z,hz⟩ := lifts _ _ _ _ subeq
  obtain ⟨l₁,u₁⟩ := abs_lt.mp h₁
  obtain ⟨l₂,u₂⟩ := abs_lt.mp h₂
  obtain ⟨l₃,u₃⟩ := abs_lt.mp h₃
  obtain ⟨l₄,u₄⟩ := abs_lt.mp h₄
  have hzn : (0:ℝ) ≤ (z:ℝ) := by linarith
  have hzp : (z:ℝ) < 1 := by linarith
  have hn : (0:ℤ) ≤ z := by exact_mod_cast hzn
  have hp : z < (1:ℤ) := by exact_mod_cast hzp
  have he : z = 0 := by omega
  rw [he, Int.cast_zero] at hz
  have ax : a-x=u-x := inj (by linarith)
  have by' : b-y=v-y := inj (by linarith)
  constructor
  · simpa using congrArg (fun t => t + x) ax
  · simpa using congrArg (fun t => t + y) by'

/-- Combine the forced slot shape with the maximum argument.
The edge and class assumptions are local obligations for the global
construction. `out i` is the actual point containing output position i.
Distinct slots can represent equal values. -/
theorem no_merged_repair {G V : Type*} [AddCommGroup G]
    (n : Fintype.card ι = 4) (mate : ι → ι)
    (inv : Function.Involutive mate) (free : ∀ i, mate i ≠ i)
    (X Y H L : Finset ι) (cl : ι → V) (high : V → Prop)
    (edge : V → V → Prop) (φ : V → ℝ) (lift : ι → ℝ)
    (xy : Disjoint X Y) (xh : Disjoint X H) (yh : Disjoint Y H)
    (nx : X.Nonempty) (ny : Y.Nonempty)
    (lx : X.card ≤ 2 → ∃ i ∈ X, i ∈ L ∧ ¬high (cl i))
    (ly : Y.card ≤ 2 → ∃ i ∈ Y, i ∈ L ∧ ¬high (cl i))
    (cover : ∀ v w, edge v w → high v ∨ high w)
    (cross : ∀ i ∈ X, ∀ j ∈ Y, i ∈ L → j ∈ L →
      mate i = j → edge (cl i) (cl j))
    (adj : ∀ i ∈ H, i ∈ L → mate i ∈ X ∪ Y → mate i ∈ L →
      edge (cl i) (cl (mate i)))
    {τ M T : ℝ} (ht : 0 ≤ τ) (hM : 100*τ < M)
    (cap : M ≤ 1/100) (lo : 2*M-14*τ ≤ T) (hi : T ≤ 2*M+2*τ)
    (cong : ∃ z : ℤ, |T - (∑ i ∈ H, lift i) - (z:ℝ)| ≤ τ)
    (dead : ∀ i ∈ H, i ∉ L → |lift i| ≤ τ)
    (repr : ∀ i ∈ H, i ∈ L → |lift i - φ (cl i)| ≤ τ)
    (hstar : ∀ v w, edge v w → high v → ¬high w → |φ v| ≤ M)
    (θ : G → ℝ) (inj : Function.Injective θ)
    (lifts : ∀ a b c d : G, a+b=c+d →
       ∃ z : ℤ, θ a + θ b - (θ c + θ d) = (z:ℝ))
    (x y a b : G) (out : ι → G)
    (repair : ∀ i j, i ≠ j → mate i ≠ j →
      a + b = out i + out j ∧ ¬ SamePair a b (out i) (out j))
    (ha : |θ (a-x)| < 1/4) (hb : |θ (b-y)| < 1/4)
    (mx : ∀ i, X = {i} → mate i ∈ H → mate i ∈ L →
      |θ (out i-x)| < 1/4 ∧ θ (out i-x) ≤ θ (a-x))
    (my : ∀ i, Y = {i} → mate i ∈ H → mate i ∈ L →
      |θ (out i-y)| < 1/4 ∧ θ (out i-y) ≤ θ (b-y)) :
    False := by
  let low := fun i => i ∈ L ∧ ¬high (cl i)
  have apart : ∀ i ∈ X, ∀ j ∈ Y, low i → low j → mate i ≠ j := by
    intro i ix j jy il jl ij
    exact (cover _ _ (cross i ix j jy il.1 jl.1 ij)).elim il.2 jl.2
  have near : ∀ i ∈ H, i ∈ L → mate i ∈ X ∪ Y → low (mate i) → |lift i| ≤ M+τ := by
    intro i ih il p pl
    have edge' := adj i ih il p pl.1
    have high' := (cover _ _ edge').resolve_right pl.2
    have hφ := hstar _ _ edge' high' pl.2
    obtain ⟨r₁,r₂⟩ := abs_le.mp (repr i ih il)
    obtain ⟨s₁,s₂⟩ := abs_le.mp hφ
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨i,j,xi,yj,ne,sep,he,live⟩ :=
    merged_shape n mate inv free X Y H L low lift xy xh yh nx ny lx ly apart
      ht hM cap lo hi cong dead near
  have mi : mate i ∈ H := by simp [he]
  have mj : mate j ∈ H := by simp [he]
  obtain ⟨ai,ma⟩ := mx i xi mi (live mi)
  obtain ⟨bj,mb⟩ := my j yj mj (live mj)
  obtain ⟨heq,hdiff⟩ := repair i j ne sep
  exact hdiff (Or.inl (maximal_offsets θ inj lifts x y a b _ _ heq ha hb ai bj ma mb))

#print axioms maximal_offsets
#print axioms no_merged_repair

#print axioms four_slots
#print axioms slot_budget
#print axioms wrap_gap
#print axioms merged_shape
end Green27.MergedHigh

end

/- 5. Green27.SparseGraph -/
section

namespace Green27.Sparse
open Finset

variable {V : Type*} [DecidableEq V]

/-- All edges are counted with both orientations. The relation N is
the closed one-step neighbourhood in the graph of pieces. -/
structure Graph (V : Type*) [DecidableEq V] where
  C : Finset V
  N : V → Finset V
  withinC : ∀ x, N x ⊆ C
  self : ∀ x ∈ C, x ∈ N x
  sym : ∀ {x y}, y ∈ N x → x ∈ N y
  E : Finset (V × V)
  rev : ∀ {x y}, (x,y) ∈ E → (y,x) ∈ E
  vert : ∀ {x y}, (x,y) ∈ E → x ∈ C
  far : ∀ {x y}, (x,y) ∈ E → ∀ z ∈ N x, z ∉ N y

namespace Graph
variable (g : Graph V)

def N₂ (x : V) := (g.N x).biUnion g.N
def N₄ (x : V) := (g.N₂ x).biUnion g.N₂

theorem sym₂ {x y : V} (h : y ∈ g.N₂ x) : x ∈ g.N₂ y := by
  obtain ⟨z,hz,hy⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨z,g.sym hy,g.sym hz⟩

theorem sym₄ {x y : V} (h : y ∈ g.N₄ x) : x ∈ g.N₄ y := by
  obtain ⟨z,hz,hy⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨z,g.sym₂ hy,g.sym₂ hz⟩

theorem self₂ {x : V} (hx : x ∈ g.C) : x ∈ g.N₂ x :=
  mem_biUnion.mpr ⟨x,g.self x hx,g.self x hx⟩
theorem self₄ {x : V} (hx : x ∈ g.C) : x ∈ g.N₄ x :=
  mem_biUnion.mpr ⟨x,g.self₂ hx,g.self₂ hx⟩

theorem sub₂ (x : V) : g.N x ⊆ g.N₂ x := by
  intro y hy
  exact mem_biUnion.mpr ⟨y,hy,g.self y (g.withinC _ hy)⟩

theorem sub₄ (x : V) : g.N₂ x ⊆ g.N₄ x := by
  intro y hy
  obtain ⟨z,hz,hy'⟩ := mem_biUnion.mp hy
  exact mem_biUnion.mpr ⟨y,hy,g.self₂ (g.withinC _ hy')⟩

theorem far₂ {x y : V} (e : (x,y) ∈ g.E) : y ∉ g.N₂ x := by
  intro h
  obtain ⟨z,hz,hy⟩ := mem_biUnion.mp h
  exact g.far e z hz (g.sym hy)

theorem apart {x y a b : V} (h : y ∉ g.N₄ x) (ha : a ∈ g.N x)
    (hb : b ∈ g.N y) : b ∉ g.N₂ a := by
  intro h'
  obtain ⟨t,ht,ht'⟩ := mem_biUnion.mp h'
  exact h (mem_biUnion.mpr ⟨t,mem_biUnion.mpr ⟨a,ha,ht⟩,
    mem_biUnion.mpr ⟨b,ht',g.sym hb⟩⟩)

theorem balls {D : ℕ} (bd : ∀ x, (g.N x).card ≤ D) (x : V) :
    (g.N₂ x).card ≤ D^2 ∧ (g.N₄ x).card ≤ D^4 := by
  have f (y : V) : (g.N₂ y).card ≤ D^2 :=
    (card_biUnion_le_card_mul (g.N y) g.N D (fun z _ => bd z)).trans
      (by rw [sq]; exact Nat.mul_le_mul_right _ (bd y))
  exact ⟨f x,(card_biUnion_le_card_mul (g.N₂ x) g.N₂ (D^2) (fun z _ => f z)).trans
    (by rw [show D^4=D^2*D^2 by ring]; exact Nat.mul_le_mul_right _ (f x))⟩

def nb (x : V) := g.C.filter fun y => (x,y) ∈ g.E
@[simp] theorem mem_nb {x y : V} : y ∈ g.nb x ↔ (x,y) ∈ g.E :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨g.vert (g.rev h),h⟩⟩

def High (x : V) := g.E.card ≤ 8*(g.nb x).card^2
def highs := g.C.filter (fun x => g.E.card ≤ 8*(g.nb x).card^2)

def Crosses : Prop :=
  ∀ x y i j, (x,y) ∈ g.E → (i,j) ∈ g.E →
    i ∉ g.N₂ x → i ∉ g.N₂ y → j ∉ g.N₂ x → j ∉ g.N₂ y →
    ((x,i) ∈ g.E ∧ (y,j) ∈ g.E) ∨ ((x,j) ∈ g.E ∧ (y,i) ∈ g.E)

theorem degree_sum (S : Finset V) :
    ∑ x ∈ S, (g.nb x).card ≤ g.E.card := by
  let t := fun x : V => ({x} : Finset V) ×ˢ g.nb x
  have hd : Set.PairwiseDisjoint (↑S) t := by
    intro i _ j _ ne
    refine disjoint_left.mpr ?_
    intro p h1 h2
    have a : p.1 = i := mem_singleton.mp (mem_product.mp h1).1
    have b : p.1 = j := mem_singleton.mp (mem_product.mp h2).1
    exact ne (a.symm.trans b)
  have sub : S.biUnion t ⊆ g.E := by
    rintro ⟨x,y⟩ h
    obtain ⟨z,_,hp⟩ := mem_biUnion.mp h
    have e : x=z := mem_singleton.mp (mem_product.mp hp).1
    exact e.symm ▸ (g.mem_nb.mp (mem_product.mp hp).2)
  have h := card_le_card sub
  rw [card_biUnion hd] at h
  simpa [t] using h

theorem high_count (ne : 0 < g.E.card) : g.highs.card^2 ≤ 8*g.E.card := by
  by_cases h : g.highs.Nonempty
  · obtain ⟨x,hx,hmin⟩ := g.highs.exists_min_image (fun y => (g.nb y).card) h
    have hx' : g.E.card ≤ 8*(g.nb x).card^2 := (mem_filter.mp hx).2
    have h1 : g.highs.card*(g.nb x).card ≤ g.E.card := by
      have h2 := sum_le_sum (s:=g.highs) (f:=fun _ => (g.nb x).card)
        (g:=fun y => (g.nb y).card) hmin
      simpa using h2.trans (g.degree_sum g.highs)
    apply Nat.le_of_mul_le_mul_right _ ne
    calc
      _ ≤ g.highs.card^2 * (8*(g.nb x).card^2) := Nat.mul_le_mul_left _ hx'
      _ = 8 * (g.highs.card*(g.nb x).card)^2 := by ring
      _ ≤ 8 * g.E.card^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)
      _ = _ := by ring
  · simp [not_nonempty_iff_eq_empty.mp h]

end Graph

namespace Graph
variable (g : Graph V)

/-- Count via the union of two rectangles for near edges and two for crossings. -/
theorem count_at_edge {x y : V} (e : (x,y) ∈ g.E) (cross : g.Crosses) :
    g.E.card ≤ 2*((g.N₂ x).card+(g.N₂ y).card)*g.C.card +
      2*(g.nb x).card*(g.nb y).card := by
  let D := g.N₂ x ∪ g.N₂ y
  have sub : g.E ⊆ ((D ×ˢ g.C) ∪ (g.C ×ˢ D)) ∪
        ((g.nb x ×ˢ g.nb y) ∪ (g.nb y ×ˢ g.nb x)) := by
    rintro ⟨i,j⟩ hij
    by_cases hi : i ∈ D
    · exact mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨hi,g.vert (g.rev hij)⟩))
    by_cases hj : j ∈ D
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨g.vert hij,hj⟩))
    rw [show D = g.N₂ x ∪ g.N₂ y from rfl, mem_union, not_or] at hi hj
    apply mem_union_right
    rcases cross x y i j e hij hi.1 hi.2 hj.1 hj.2 with ⟨a,b⟩ | ⟨a,b⟩
    · exact mem_union_left _ (mem_product.mpr ⟨g.mem_nb.mpr a,g.mem_nb.mpr b⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨g.mem_nb.mpr b,g.mem_nb.mpr a⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  refine (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)).trans ?_
  simp only [card_product]
  have h : D.card ≤ (g.N₂ x).card+(g.N₂ y).card := card_union_le _ _
  nlinarith [Nat.mul_le_mul_right g.C.card h]

theorem high_cover {D : ℕ} (bd : ∀ x, (g.N x).card ≤ D)
    (large : 8*D^2*g.C.card ≤ g.E.card) (cross : g.Crosses)
    {x y : V} (e : (x,y) ∈ g.E) : g.High x ∨ g.High y := by
  have est := g.count_at_edge e cross
  have hb := Nat.mul_le_mul_right g.C.card
    (Nat.add_le_add (g.balls bd x).1 (g.balls bd y).1)
  unfold High
  by_contra! h
  nlinarith [sq_nonneg (((g.nb x).card : ℤ) - (g.nb y).card)]

def incident := g.highs.filter fun h => ∃ x ∈ g.nb h, x ∉ g.highs

theorem high_iff {x : V} (hx : x ∈ g.C) : x ∈ g.highs ↔ g.High x :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hx,h⟩⟩

theorem incident_iff {h : V} :
    h ∈ g.incident ↔ g.High h ∧ ∃ x, (x,h) ∈ g.E ∧ ¬g.High x := by
  constructor
  · intro hh
    obtain ⟨a,x,hx,hL⟩ := mem_filter.mp hh
    have e := g.rev (g.mem_nb.mp hx)
    exact ⟨(mem_filter.mp a).2,x,e,fun h => hL ((g.high_iff (g.vert e)).mpr h)⟩
  · rintro ⟨a,x,e,hL⟩
    exact mem_filter.mpr ⟨(g.high_iff (g.vert (g.rev e))).mpr a,
      x,g.mem_nb.mpr (g.rev e),fun h => hL ((mem_filter.mp h).2)⟩

/-- If a low vertex is far from a fixed low/high edge, then any sufficiently
large star at that vertex also contains the fixed high endpoint. -/
theorem force_off {x y h : V} (low : ¬g.High x) (ey : (y,h) ∈ g.E)
    (lowY : ¬g.High y) (hx : x ∉ g.N₄ y ∪ g.N₄ h)
    (big : (g.N₄ y ∪ g.N₄ h).card < (g.nb x).card)
    (cross : g.Crosses) (cover : ∀ {a b}, (a,b) ∈ g.E → g.High a ∨ g.High b) :
    (x,h) ∈ g.E := by
  obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card big
  rw [mem_union,not_or] at hx hz'
  rcases cross y h x z ey (g.mem_nb.mp hz)
    (fun a => hx.1 (g.sub₄ _ a)) (fun a => hx.2 (g.sub₄ _ a))
    (fun a => hz'.1 (g.sub₄ _ a)) (fun a => hz'.2 (g.sub₄ _ a)) with h1|h2
  · exact ((cover h1.1).elim lowY low).elim
  · exact g.rev h2.2

end Graph

#print axioms Graph.high_cover
#print axioms Graph.force_off
#print axioms Graph.high_count

namespace Graph
variable (g : Graph V)

theorem badPairs {D : ℕ} (bd : ∀ x, (g.N x).card ≤ D)
    (S : Finset V) (f : V → V) :
    (S.biUnion fun x => (g.N₄ (f x)) ×ˢ ({x} : Finset V)).card ≤ S.card*D^4 ∧
    (S.biUnion fun x => ({x} : Finset V) ×ˢ (g.N₄ (f x))).card ≤ S.card*D^4 := by
  constructor <;> apply card_biUnion_le_card_mul <;> intro x _ <;>
    simpa using (g.balls bd (f x)).2

theorem two_far {D : ℕ} (bd : ∀ x, (g.N x).card ≤ D)
    {S : Finset V} (hs : 3*D^4 < S.card) (f : V → V) :
    ∃ x ∈ S, ∃ y ∈ S, y ∉ g.N₄ x ∧ y ∉ g.N₄ (f x) ∧ x ∉ g.N₄ (f y) := by
  let B := fun z : V => ({z} : Finset V) ×ˢ g.N₄ z
  let B' := fun z : V => ({z} : Finset V) ×ˢ g.N₄ (f z)
  let B'' := fun z : V => g.N₄ (f z) ×ˢ ({z} : Finset V)
  let T := (S.biUnion B ∪ S.biUnion B') ∪ S.biUnion B''
  have ht : T.card < (S ×ˢ S).card := by
    refine lt_of_le_of_lt ((card_union_le _ _).trans
        (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
          (g.badPairs bd S id).2 (g.badPairs bd S f).2)) (g.badPairs bd S f).1)) ?_
    rw [card_product]
    nlinarith [Nat.mul_lt_mul_of_pos_left hs (show 0 < S.card by omega)]
  obtain ⟨⟨x,y⟩,hp,hout⟩ := exists_mem_notMem_of_card_lt_card ht
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  refine ⟨x,hx,y,hy,?_,?_,?_⟩
  · intro e
    exact hout (mem_union_left _ (mem_union_left _
      (mem_biUnion.mpr ⟨x,hx,mem_product.mpr ⟨mem_singleton_self _,e⟩⟩)))
  · intro e
    exact hout (mem_union_left _ (mem_union_right _
      (mem_biUnion.mpr ⟨x,hx,mem_product.mpr ⟨mem_singleton_self _,e⟩⟩)))
  · intro e
    exact hout (mem_union_right _ (mem_biUnion.mpr
      ⟨y,hy,mem_product.mpr ⟨e,mem_singleton_self _⟩⟩))

theorem star_subset {D : ℕ} (bd : ∀ x, (g.N x).card ≤ D)
    (cross : g.Crosses) (cover : ∀ {a b}, (a,b) ∈ g.E → g.High a ∨ g.High b)
    {X : Finset V} (big : 5*D^4 < X.card)
    (rich : ∀ x ∈ X, ¬g.High x ∧ 2*D^4 < (g.nb x).card)
    {h : V} (hh : h ∈ g.incident) :
    ∃ S : Finset V, S ⊆ X ∧ 3*D^4 < S.card ∧ ∀ x ∈ S, (x,h) ∈ g.E := by
  obtain ⟨_,y,ey,ly⟩ := g.incident_iff.mp hh
  let T := g.N₄ y ∪ g.N₄ h
  have q : T.card ≤ 2*D^4 := (card_union_le _ _).trans (by
    rw [two_mul]
    exact Nat.add_le_add (g.balls bd _).2 (g.balls bd _).2)
  refine ⟨X \ T,sdiff_subset,?_,?_⟩
  · have hp := card_sdiff_add_card_inter X T
    have hi := card_le_card (show X ∩ T ⊆ T from fun _ e => (mem_inter.mp e).2)
    omega
  · intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    exact g.force_off (rich x a).1 ey ly b (q.trans_lt (rich x a).2) cross cover

end Graph
#print axioms Graph.two_far
#print axioms Graph.star_subset

end Green27.Sparse

end

/- 6. Green27.SparsePieces -/
section

namespace Green27.Sparse
open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Normalized classes. We use zero for discarded positions. -/
structure Chart (G : Type*) [AddCommGroup G] [DecidableEq G] extends Graph G where
  A : Finset G
  nus : NoUniqueSums A
  nozero : 0 ∉ C
  l : G → G
  r : G → G
  labels : ∀ z ∈ A, (l z = 0 ∨ l z ∈ C) ∧ (r z = 0 ∨ r z ∈ C)
  F : Finset G
  zero : 0 ∈ F
  err : ∀ z ∈ A, z-(l z+r z) ∈ F
  realize : ∀ x y, (x,y) ∈ E ↔ x ∈ C ∧ y ∈ C ∧ y ∉ toGraph.N₂ x ∧
    ∃ z ∈ A, SamePair x y (l z) (r z)

/-- Real lifts compatible with addition modulo one. -/
structure Turn (G : Type*) [AddCommGroup G] where
  f : G → ℝ
  inj : Function.Injective f
  zero : f 0 = 0
  add : ∀ x y, ∃ z : ℤ, f (x+y) = f x + f y + (z:ℝ)

namespace Turn
variable (t : Turn G)

theorem four (x y a b : G) (e : x+y=a+b) :
    ∃ z : ℤ, t.f x + t.f y - (t.f a + t.f b) = (z:ℝ) := by
  obtain ⟨i,hi⟩ := t.add x y
  obtain ⟨j,hj⟩ := t.add a b
  rw [e,hj] at hi
  exact ⟨j-i,by push_cast; linarith⟩

def neg : Turn G where
  f x := -t.f x
  inj := fun _ _ h => t.inj (neg_injective h)
  zero := by simp [t.zero]
  add := by
    intro x y
    obtain ⟨i,e⟩ := t.add x y
    exact ⟨-i,by push_cast; linarith⟩

theorem sum_lift {ι : Type*} (s : Finset ι) (u : ι → G) :
    ∃ z : ℤ, t.f (∑ i ∈ s, u i) = (∑ i ∈ s, t.f (u i)) + (z:ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp [t.zero]⟩
  | @insert i s hi ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨j,hj⟩ := t.add (u i) (∑ i ∈ s, u i)
    refine ⟨z+j,?_⟩
    rw [sum_insert hi,sum_insert hi,hj,hz]
    push_cast
    ring

theorem piece_bound {ι : Type*} (s : Finset ι) (v : ι → G) (x y : G)
    {τ : ℝ} (err : |t.f (x+y-∑ i ∈ s, v i)| ≤ τ) :
    ∃ z : ℤ, |t.f x + t.f y - (∑ i ∈ s, t.f (v i)) - (z:ℝ)| ≤ τ := by
  obtain ⟨i,e⟩ := t.four x y (x+y-∑ j ∈ s, v j) (∑ j ∈ s, v j)
    (sub_add_cancel _ _).symm
  obtain ⟨j,h⟩ := t.sum_lift s v
  refine ⟨i+j,?_⟩
  convert err using 2
  push_cast
  linarith

end Turn

abbrev Slot := Fin 4

def mate4 (i : Slot) : Slot := ![1,0,3,2] i
theorem mate_invol : Function.Involutive mate4 := by
  intro i; fin_cases i <;> rfl
theorem mate_free (i : Slot) : mate4 i ≠ i := by fin_cases i <;> decide

def output (u v : G) (i : Slot) : G := ![u,u,v,v] i

namespace Chart
variable (d : Chart G)

def At (z x y : G) := z ∈ d.A ∧ SamePair x y (d.l z) (d.r z)
theorem At.symm {d : Chart G} {z x y : G} (h : d.At z x y) : d.At z y x := by
  refine ⟨h.1,?_⟩
  rcases h.2 with h|h
  · exact Or.inr h.symm
  · exact Or.inl h.symm

theorem At.error {d : Chart G} {z x y : G} (h : d.At z x y) : z-(x+y) ∈ d.F := by
  rcases h with ⟨hz,h|h⟩
  · rw [h.1,h.2]; exact d.err z hz
  · rw [h.1,h.2,add_comm (d.r z)]; exact d.err z hz

def val (u v : G) : Slot → G := ![d.l u,d.r u,d.l v,d.r v]

theorem atSlot {u v : G} (hu : u ∈ d.A) (hv : v ∈ d.A) (i : Slot) :
    d.At (output u v i) (d.val u v i) (d.val u v (mate4 i)) := by
  fin_cases i
  · exact ⟨hu, Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨hu, Or.inr ⟨rfl,rfl⟩⟩
  · exact ⟨hv, Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨hv, Or.inr ⟨rfl,rfl⟩⟩

theorem val_ok {u v : G} (hu : u ∈ d.A) (hv : v ∈ d.A) (i : Slot) :
    d.val u v i = 0 ∨ d.val u v i ∈ d.C := by
  fin_cases i
  · exact (d.labels u hu).1
  · exact (d.labels u hu).2
  · exact (d.labels v hv).1
  · exact (d.labels v hv).2

theorem At.edge {d : Chart G} {z x y : G} (a : d.At z x y)
    (hx : x ∈ d.C) (hy : y ∈ d.C) (sep : y ∉ d.N₂ x) : (x,y) ∈ d.E :=
  (d.realize x y).mpr ⟨hx,hy,sep,z,a⟩

theorem edgeAt {x y : G} (e : (x,y) ∈ d.E) : ∃ z, d.At z x y :=
  ((d.realize x y).mp e).2.2.2

def Paid (x : G) := ∃ u v : G, (u=0 ∨ u ∈ d.highs) ∧
  (v=0 ∨ v ∈ d.highs) ∧ x-(u+v) ∈ d.F

/-- A piece contains the sole input x and the indexed outputs. -/
structure Alone (d : Chart G) (v : Slot → G) (x : G) (s : Finset Slot) : Prop where
  ne : s.Nonempty
  link : ∀ i ∈ s, v i ∈ d.C → v i ∈ d.N x
  matchOne : ∀ i, s = {i} → v i = x
  price : x - ∑ i ∈ s, v i ∈ d.F

theorem Alone.low {d : Chart G} {v : Slot → G} {x : G} {s : Finset Slot}
    (p : d.Alone v x s) (unpaid : ¬d.Paid x)
    (valid : ∀ i, v i = 0 ∨ v i ∈ d.C) (small : s.card ≤ 2) :
    ∃ i ∈ s, v i ∈ d.C ∧ ¬d.High (v i) := by
  by_contra! h
  have each (i : Slot) (hi : i ∈ s) : v i = 0 ∨ v i ∈ d.highs := by
    rcases valid i with a | a
    · exact Or.inl a
    · exact Or.inr ((d.high_iff a).mpr (h i hi a))
  have cost := p.price
  have pos := card_pos.mpr p.ne
  apply unpaid
  rcases (show s.card = 1 ∨ s.card = 2 by omega) with k|k
  · obtain ⟨i,hi⟩ := card_eq_one.mp k
    exact ⟨v i,0,each i (by simp [hi]),Or.inl rfl,by simpa [hi] using cost⟩
  · obtain ⟨i,j,ne,e⟩ := card_eq_two.mp k
    exact ⟨v i,v j,each i (by simp [e]),each j (by simp [e]),by simpa [e,ne] using cost⟩

end Chart

#print axioms Turn.piece_bound
#print axioms Chart.Alone.low


abbrev block (p : Slot → ℕ) (i : ℕ) := univ.filter fun j => p j = i
@[simp] theorem inblock {p : Slot → ℕ} {i : ℕ} {j : Slot} :
    j ∈ block p i ↔ p j = i := by simp [block]

theorem block_disjoint {p : Slot → ℕ} {i j : ℕ} (h : i ≠ j) :
    Disjoint (block p i) (block p j) :=
  disjoint_left.mpr fun _ x y => h ((inblock.mp x).symm.trans (inblock.mp y))

/-- Partitions of four inputs and four outputs by a common piece index.
Inputs here are live. The conditions state the consequences of identifying
opposite two-term pieces and discarding singletons. -/
structure Pieces (d : Chart G) (q v : Slot → G) where
  pin : Slot → ℕ
  pout : Slot → ℕ
  linked : ∀ i j, pin i = pin j → q j ∈ d.N (q i)
  touches : ∀ i j, pin i = pout j → v j ∈ d.C → v j ∈ d.N (q i)
  balance : ∀ k, (∑ i ∈ block pin k, q i) - (∑ i ∈ block pout k, v i) ∈ d.F
  not_single : ∀ i, block pin (pin i) = {i} → (block pout (pin i)).Nonempty
  identify : ∀ i j, block pin (pin i) = {i} → block pout (pin i) = {j} → v j = q i

namespace Pieces
variable {d : Chart G} {q v : Slot → G} (s : Pieces d q v)
abbrev part (i : Slot) := block s.pout (s.pin i)

theorem alone (i : Slot) (h : ∀ j, j ≠ i → q j ∉ d.N (q i)) :
    d.Alone v (q i) (s.part i) := by
  have hs : block s.pin (s.pin i) = {i} := by
    ext j
    rw [inblock,mem_singleton]
    exact ⟨fun e => by_contra fun ne => h j ne (s.linked i j e.symm),fun e => by rw [e]⟩
  exact ⟨s.not_single i hs,fun j hj => s.touches i j (inblock.mp hj).symm,
    fun j => s.identify i j hs,by simpa only [hs,sum_singleton] using s.balance (s.pin i)⟩

theorem disjoint {i j : Slot} (h : q j ∉ d.N (q i)) :
    Disjoint (s.part i) (s.part j) :=
  block_disjoint fun e => h (s.linked i j e)

include s in
theorem all_separate (h : ∀ i j, j ≠ i → q j ∉ d.N (q i)) :
    ∃ f : Slot → Slot, Function.Injective f ∧ ∀ i, v (f i) = q i := by
  have hex : ∀ i, ∃ w, w ∈ s.part i := fun i => (s.alone i (h i)).ne
  choose f hf using hex
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    exact disjoint_left.mp (s.disjoint (h i j (Ne.symm ne))) (hf i) (e.symm ▸ hf j)
  have sur := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩).2
  refine ⟨f,inj,fun i => (s.alone i (h i)).matchOne (f i) ?_⟩
  ext a
  rw [mem_singleton]
  constructor
  · intro ha
    obtain ⟨j,rfl⟩ := sur a
    by_cases e : j=i
    · rw [e]
    exact (disjoint_left.mp (s.disjoint (h i j e)) ha (hf j)).elim
  · rintro rfl
    exact hf i

end Pieces

namespace Chart
variable (d : Chart G)

/-- For each genuine repair with the indicated four live inputs,
an output partition can be selected. The order of each input pair is free. -/
def Split : Prop :=
  ∀ a b x h y k u v, (x,h) ∈ d.E → (y,k) ∈ d.E →
    d.At a x h → d.At b y k → u ∈ d.A → v ∈ d.A →
    a+b=u+v → ¬SamePair a b u v →
    Nonempty (Pieces d ![x,h,y,k] (d.val u v))

theorem out_pair {a b u v : G} (he : a+b=u+v) (hd : ¬ SamePair a b u v)
    (i j : Slot) (ne : i ≠ j) (sep : mate4 i ≠ j) :
    a+b = output u v i + output u v j ∧ ¬ SamePair a b (output u v i) (output u v j) := by
  have alt : (output u v i = u ∧ output u v j = v) ∨
      (output u v i = v ∧ output u v j = u) := by
    fin_cases i <;> fin_cases j <;>
      first | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩ | exact (ne rfl).elim | exact (sep rfl).elim
  rcases alt with ⟨h1,h2⟩|⟨h1,h2⟩
  · rw [h1,h2]; exact ⟨he,hd⟩
  · rw [h1,h2,add_comm v]
    exact ⟨he,fun q => hd (samePair_trans q (Or.inr ⟨rfl,rfl⟩))⟩

theorem pair_options (f : Slot → Slot) (inj : Function.Injective f) :
    (mate4 (f 0) = f 1 ∧ mate4 (f 2) = f 3) ∨
    (mate4 (f 0) = f 2 ∧ mate4 (f 1) = f 3) ∨
    (mate4 (f 0) = f 3 ∧ mate4 (f 1) = f 2) := by
  have other (a b c : Slot) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
      (hb : b ≠ 0) (hc : c ≠ 0) (eq : mate4 (f 0) = f a) : mate4 (f b) = f c := by
    have hcard : Fintype.card Slot = 4 := by decide
    have mne : mate4 (f 0) ≠ f c := by rw [eq]; exact inj.ne hac
    rcases MergedHigh.four_slots hcard mate4 mate_invol mate_free
        (inj.ne hc.symm) mne (f b) (inj.ne hb) (inj.ne hbc) with e|e
    · have g : f b = f a := by rw [← eq, ← e, mate_invol]
      exact (hab (inj g).symm).elim
    · exact e
  have h := mate_free (f 0)
  obtain ⟨i,hi⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩).2 (mate4 (f 0))
  have hi' := hi.symm
  fin_cases i
  · exact (h hi').elim
  · exact Or.inl ⟨hi',other 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) hi'⟩
  · exact Or.inr (Or.inl ⟨hi',other 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) hi'⟩)
  · exact Or.inr (Or.inr ⟨hi',other 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) hi'⟩)

end Chart
#print axioms Pieces.all_separate
#print axioms Chart.pair_options

end Green27.Sparse

end

/- 7. Green27.SparseCross -/
section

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

end

/- 8. Green27.SparseHigh -/
section

namespace Green27.Sparse
open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

namespace Chart
variable (d : Chart G)

theorem Alone.single {v : Slot → G} {x : G} {s : Finset Slot}
    (p : d.Alone v x s) (hs : s.card = 1) {i} (hi : i ∈ s) : v i = x := by
  obtain ⟨j,e⟩ := card_eq_one.mp hs
  rw [e, mem_singleton] at hi
  exact hi.symm ▸ p.matchOne j e

/-- No repair survives when the two chosen low stars attain their maxima
and both of their high labels approach the largest incident phase. -/
theorem no_stars (sp : d.Split) {t : Turn G} {τ M : ℝ}
    (test : d.Test t τ) (cv : d.Covers)
    (ht : 0 ≤ τ) (large : 100*τ < M) (cap : M ≤ 1/100)
    (hm : ∀ w ∈ d.incident, |t.f w| ≤ M)
    {x y h k a b : G} (sx : d.Star t x h a) (sy : d.Star t y k b)
    (lh : M-2*τ ≤ t.f h) (lk : M-2*τ ≤ t.f k)
    (far : y ∉ d.N₄ x) (fy : y ∉ d.N₄ h) (fx : x ∉ d.N₄ k) :
    False := by
  have tiny : τ ≤ 1/100 := by linarith
  obtain ⟨u,v,hu,hv,he,hd⟩ := d.alternative sx.point.1 sy.point.1
  obtain ⟨p⟩ := sp a b x h y k u v sx.edge sy.edge sx.point sy.point hu hv he hd
  have nxh : h ∉ d.N x := fun q => d.far₂ sx.edge (d.sub₂ _ q)
  have nyk : k ∉ d.N y := fun q => d.far₂ sy.edge (d.sub₂ _ q)
  have red {x y : G} (ne : y ∉ d.N₄ x) : y ∉ d.N x := fun q =>
    ne (d.sub₄ _ (d.sub₂ _ q))
  have a0 (j : Slot) (hj : p.pin 0 = p.pin j) : j = 0 := by
    have e := p.linked 0 j hj
    fin_cases j
    · rfl
    · exact (nxh e).elim
    · exact (red far e).elim
    · exact (red fx (d.sym e)).elim
  have a2 (j : Slot) (hj : p.pin 2 = p.pin j) : j = 2 := by
    have e := p.linked 2 j hj
    fin_cases j
    · exact (red far (d.sym e)).elim
    · exact (red fy (d.sym e)).elim
    · rfl
    · exact (nyk e).elim
  have ax : d.Alone (d.val u v) x (p.part 0) := p.only_input 0 a0
  have ay : d.Alone (d.val u v) y (p.part 2) := p.only_input 2 a2
  obtain ⟨H,hx,hy,price,Hpart⟩ := p.combine a0 a2
  let l := d.val u v
  let L := univ.filter (fun i => l i ∈ d.C)
  have memL (i : Slot) : i ∈ L ↔ l i ∈ d.C := by simp [L]
  have mx (s : Finset Slot) (z : G) (q : d.Alone l z s) (unpaid : ¬d.Paid z)
      (hc : s.card ≤ 2) : ∃ i ∈ s, i ∈ L ∧ ¬d.High (l i) := by
    obtain ⟨i,hi,e1,e2⟩ := q.low unpaid (d.val_ok hu hv) hc
    exact ⟨i, hi, (memL i).mpr e1, e2⟩
  have separated (i : Slot) (hi : i ∈ H) (li : i ∈ L)
      (j : Slot) (hj : j ∈ p.part 0 ∪ p.part 2) (lj : j ∈ L) :
      l i ∉ d.N₂ (l j) := by
    have h := Hpart i hi ((memL i).mp li)
    rcases h with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂⟩
    · change l i = _ ∨ l i = _ at h₁
      rcases mem_union.mp hj with hj|hj
      · have e : l j = x := Alone.single d ax h₂ hj
        rw [e]
        rcases h₁ with heq | heq <;> rw [heq]
        · exact d.far₂ sx.edge
        · exact fun a => fx (d.sub₄ _ (d.sym₂ a))
      · have e : l j = y := Alone.single d ay h₃ hj
        rw [e]
        rcases h₁ with heq | heq <;> rw [heq]
        · exact fun a => fy (d.sub₄ _ (d.sym₂ a))
        · exact d.far₂ sy.edge
    · rcases mem_union.mp hj with hj|hj
      · exact fun a => d.apart fx h₂ (ax.link j hj ((memL j).mp lj)) (d.sym₂ a)
      · exact fun a => d.apart fy h₁ (ay.link j hj ((memL j).mp lj)) (d.sym₂ a)
  have move (i : Slot) (hi : i ∈ H) (li : i ∈ L)
      (hj : mate4 i ∈ p.part 0 ∪ p.part 2) (lj : mate4 i ∈ L) :
      (l i, l (mate4 i)) ∈ d.E :=
    (d.atSlot hu hv i).edge ((memL i).mp li) ((memL _).mp lj)
      (fun a => separated i hi li _ hj lj (d.sym₂ a))
  have onStar (z w o : G) (S : d.Star t z w o) (s : Finset Slot)
      (A : d.Alone l z s) (sub : s ⊆ p.part 0 ∪ p.part 2)
      (i : Slot) (eq : s = {i}) (hi : mate4 i ∈ H) (li : mate4 i ∈ L) :
      |t.f (output u v i-z)| < 1/4 ∧ t.f (output u v i-z) ≤ t.f (o-z) := by
    have e : l i = z := A.matchOne i eq
    have hz := (memL i).mpr (e.symm ▸ d.vert S.edge)
    have sep := separated _ hi li i (sub (by simp [eq])) hz
    have inc : d.At (output u v i) z (l (mate4 i)) := e ▸ d.atSlot hu hv i
    have ed := inc.edge (d.vert S.edge) ((memL _).mp li) (by rwa [e] at sep)
    exact ⟨(d.star_offset test tiny cv S.xlow ed inc).2,S.top _ _ ed inc⟩
  have hiH : h ∈ d.incident :=
    d.incident_iff.mpr ⟨(cv sx.edge).resolve_left sx.xlow, x,sx.edge,sx.xlow⟩
  have hiK : k ∈ d.incident :=
    d.incident_iff.mpr ⟨(cv sy.edge).resolve_left sy.xlow, y,sy.edge,sy.xlow⟩
  have mh := (abs_le.mp (hm _ hiH)).2
  have mk := (abs_le.mp (hm _ hiK)).2
  apply MergedHigh.no_merged_repair (ι:=Slot) (by decide) mate4 mate_invol mate_free
    (p.part 0) (p.part 2) H L l d.High (fun v w => (v,w) ∈ d.E)
    t.f (fun i => t.f (l i))
    (p.disjoint (i:=0) (j:=2) (red far)) hx hy ax.ne ay.ne
    (mx _ _ ax sx.unpaid) (mx _ _ ay sy.unpaid) (fun _ _ e => cv e) _ move
    ht large cap (T:=t.f h+t.f k) (by linarith) (by linarith)
    (t.piece_bound H l h k (test.2.1 _ price)) _ _ _
    t.f t.inj t.four x y a b (output u v) (out_pair he hd)
    (d.star_offset test tiny cv sx.xlow sx.edge sx.point).2
    (d.star_offset test tiny cv sy.xlow sy.edge sy.point).2
    (onStar _ _ _ sx _ ax subset_union_left) (onStar _ _ _ sy _ ay subset_union_right)
  · intro i ix j jy il jl e
    have s := d.apart far (ax.link i ix ((memL _).mp il)) (ay.link j jy ((memL _).mp jl))
    have pair := d.atSlot hu hv i
    rw [e] at pair
    exact pair.edge ((memL _).mp il) ((memL _).mp jl) s
  · intro i _ ni
    have z : l i = 0 := (d.val_ok hu hv i).resolve_right (fun h => ni ((memL _).mpr h))
    change |t.f (l i)| ≤ τ
    simpa [z,t.zero] using ht
  · intro i _ _
    simpa using ht
  · intro v w e hv hw
    exact hm _ (d.incident_iff.mpr ⟨hv,w,d.rev e,hw⟩)

end Chart
#print axioms Chart.no_stars

namespace Chart
variable (d : Chart G)

theorem positive_max_impossible {D : ℕ} (bd : ∀ x, (d.N x).card ≤ D)
    (sp : d.Split) (big : 8*D^2*d.C.card ≤ d.E.card)
    {X : Finset G} (many : 5*D^4 < X.card)
    (rich : ∀ x ∈ X, ¬ d.High x ∧ ¬ d.Paid x ∧ 2*D^4 < (d.nb x).card)
    {t : Turn G} {τ : ℝ} (test : d.Test t τ)
    {h₀ : G} (h0 : h₀ ∈ d.incident)
    (maximal : ∀ w ∈ d.incident, |t.f w| ≤ t.f h₀)
    (large : 100*τ < t.f h₀) : False := by
  have pos : 0 ≤ τ := le_trans (abs_nonneg _) (test.2.1 _ d.zero)
  have cap := (abs_le.mp (test.2.2 h₀ (mem_filter.mp h0).1)).2
  have tiny : τ ≤ 1/100 := by linarith
  have cross := d.crossing sp t (fun z hz => lt_of_le_of_lt (test.2.1 z hz) (by linarith))
  have cv : d.Covers := fun e => d.high_cover bd big cross e
  obtain ⟨S,hS,hcard,force⟩ := d.star_subset bd cross cv many
    (fun x hx => ⟨(rich x hx).1,(rich x hx).2.2⟩) h0
  have existsStar : ∀ x ∈ S, ∃ h a, d.Star t x h a := fun x hx =>
    d.choose_star t (rich x (hS hx)).1 (rich x (hS hx)).2.1 (force x hx)
  choose! f vals hf using existsStar
  obtain ⟨x,hx,y,hy,far,fy,fx⟩ := d.two_far bd hcard f
  exact d.no_stars sp test cv pos large cap maximal (hf _ hx) (hf _ hy)
    (d.star_large test tiny cv (hf _ hx) (force _ hx))
    (d.star_large test tiny cv (hf _ hy) (force _ hy))
    far fy fx

/-- Equation (3.1), for every admissible turn, with numerical size
requirements in place of asymptotic shorthand. -/
theorem high_phase_bound {D : ℕ} (bd : ∀ x, (d.N x).card ≤ D)
    (sp : d.Split) (big : 8*D^2*d.C.card ≤ d.E.card)
    {X : Finset G} (many : 5*D^4 < X.card)
    (rich : ∀ x ∈ X, ¬ d.High x ∧ ¬ d.Paid x ∧ 2*D^4 < (d.nb x).card)
    {t : Turn G} {τ : ℝ} (test : d.Test t τ) :
    ∀ h ∈ d.incident, |t.f h| ≤ 100*τ := by
  intro h hh
  obtain ⟨w,hw,top⟩ := d.incident.exists_max_image (fun x => |t.f x|) ⟨h,hh⟩
  apply le_trans (top h hh)
  by_contra! large
  by_cases pos : 0 ≤ t.f w
  · have hi := abs_of_nonneg pos
    exact d.positive_max_impossible bd sp big many rich test hw
      (fun v hv => (top v hv).trans_eq hi) (large.trans_eq hi)
  · have hi := abs_of_neg (lt_of_not_ge pos)
    have tn : d.Test t.neg τ := by
      refine ⟨t.minus test.1,fun z hz => ?_,fun z hz => ?_⟩
      · simpa [Turn.neg] using test.2.1 z hz
      · simpa [Turn.neg] using test.2.2 z hz
    exact d.positive_max_impossible bd sp big many rich tn hw
      (fun v hv => by simpa [Turn.neg] using (top v hv).trans_eq hi) (large.trans_eq hi)

end Chart
#print axioms Chart.high_phase_bound

end Green27.Sparse

end

/- 9. Green27.SparseReduce -/
section

namespace Green27.Sparse
open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

namespace Turn
variable (t : Turn G)
theorem short_add (std : t.Bounded) {x y : G} {u v : ℝ}
    (hx : |t.f x| ≤ u) (hy : |t.f y| ≤ v) (small : u+v < 1/2) :
    |t.f (x+y)| ≤ u+v := by
  obtain ⟨z,e⟩ := t.add x y
  obtain ⟨l,r⟩ := abs_le.mp (std (x+y))
  obtain ⟨a,b⟩ := abs_le.mp hx
  obtain ⟨c,d⟩ := abs_le.mp hy
  have p : (-1:ℝ) < (z:ℝ) := by linarith
  have q : (z:ℝ) < 1 := by linarith
  have p' : (-1:ℤ) < z := by exact_mod_cast p
  have q' : z < (1:ℤ) := by exact_mod_cast q
  rw [show z=0 by omega, Int.cast_zero] at e
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end Turn

/-- The cover is fixed before the turn is chosen. The very same ordinary
centre works for all tests, even if the test includes additional marks. -/
def TailCover (A F H R : Finset G) (ε τ : ℝ) : Prop :=
  ∀ z ∈ A, (∀ t : Turn G, t.Bounded → (∀ f ∈ F, |t.f f| ≤ τ) →
      (∀ h ∈ H, |t.f h| ≤ ε) → |t.f z| ≤ 5*ε) ∨
    ∃ r ∈ R, ∀ t : Turn G, t.Bounded → (∀ f ∈ F, |t.f f| ≤ τ) →
      (∀ h ∈ H, |t.f h| ≤ ε) → |t.f (z-r)| ≤ 103*τ

namespace Chart
variable (d : Chart G)
def pairs (S : Finset (G × G)) := S.image fun p => p.1+p.2
def base := insert 0 (d.C ∪ (d.C.biUnion (fun x => (d.N₂ x).image (fun y => x+y))))

theorem base_count {D : ℕ} (bd : ∀ x, (d.N x).card ≤ D) :
    d.base.card ≤ d.C.card + d.C.card*D^2 + 1 := by
  unfold base
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (card_union_le _ _).trans
  exact Nat.add_le_add_left (card_biUnion_le_card_mul d.C
    (fun x => (d.N₂ x).image (fun y => x+y)) (D^2)
    (fun x _ => card_image_le.trans (d.balls bd x).1)) _

theorem base_or_edge {z : G} (hz : z ∈ d.A) :
    d.l z + d.r z ∈ d.base ∨ (d.l z,d.r z) ∈ d.E := by
  obtain ⟨p,q⟩ := d.labels z hz
  rcases p with p|p <;> rcases q with q|q
  · left; simp [base,p,q]
  · left; simp [base,p,q]
  · left; simp [base,p,q]
  by_cases h : d.r z ∈ d.N₂ (d.l z)
  · left
    exact mem_insert_of_mem (mem_union_right _
      (mem_biUnion.mpr ⟨_,p,mem_image.mpr ⟨_,h,rfl⟩⟩))
  · exact Or.inr ((d.realize _ _).mpr ⟨p,q,h,z,hz,samePair_refl _ _⟩)

theorem edges_le : d.E.card ≤ 2*d.A.card := by
  let f := fun z => (d.l z,d.r z)
  let g := fun z => (d.r z,d.l z)
  have sub : d.E ⊆ d.A.image f ∪ d.A.image g := by
    rintro ⟨x,y⟩ he
    obtain ⟨z,hz,hpair⟩ := d.edgeAt he
    rcases hpair with h|h
    · exact mem_union_left _ (mem_image.mpr ⟨z,hz,Prod.ext h.1.symm h.2.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨z,hz,Prod.ext h.1.symm h.2.symm⟩)
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))

theorem fine_cover {S : Finset G} {ε τ : ℝ} (ht : 0 ≤ τ)
    (z x y : G) (atZ : d.At z x y) (mem : x+y ∈ S) :
    ∃ r ∈ S, ∀ t : Turn G, t.Bounded → (∀ f ∈ d.F, |t.f f| ≤ τ) →
      (∀ h ∈ d.highs, |t.f h| ≤ ε) → |t.f (z-r)| ≤ 103*τ :=
  ⟨_,mem,fun _ _ hf _ => (hf _ atZ.error).trans (by linarith)⟩

theorem paid_bound {x : G} (hx : d.Paid x)
    {ε τ : ℝ} (he : 0 ≤ ε) (ht : τ ≤ ε) (sm : ε ≤ 1/100)
    {t : Turn G} (std : t.Bounded) (hf : ∀ f ∈ d.F, |t.f f| ≤ τ)
    (hh : ∀ h ∈ d.highs, |t.f h| ≤ ε) : |t.f x| ≤ 3 * ε := by
  obtain ⟨u,v,l,r,err⟩ := hx
  have ctl (w : G) (h : w = 0 ∨ w ∈ d.highs) : |t.f w| ≤ ε := by
    rcases h with rfl|h
    · simpa [t.zero] using he
    · exact hh _ h
  have h1 := t.short_add std (ctl u l) (ctl v r) (by linarith)
  have h2 := t.short_add std (hf _ err) h1 (by linarith)
  rw [sub_add_cancel] at h2
  exact h2.trans (by linarith)

theorem old {x h z : G} (az : d.At z x h)
    (xh : x ∈ d.highs ∨ d.Paid x) (hh : h ∈ d.highs)
    {ε τ : ℝ} (he : 0 ≤ ε) (ht : τ ≤ ε) (sm : ε ≤ 1/100) :
    ∀ t : Turn G, t.Bounded → (∀ f ∈ d.F, |t.f f| ≤ τ) →
      (∀ h ∈ d.highs, |t.f h| ≤ ε) → |t.f z| ≤ 5*ε := by
  intro t std hf hl
  have lo : |t.f x| ≤ 3*ε :=
    xh.elim (fun h => (hl _ h).trans (by linarith))
      (fun h => d.paid_bound h he ht sm std hf hl)
  have pair := t.short_add std lo (hl h hh) (by linarith)
  have res := t.short_add std (hf _ az.error) pair (by linarith)
  rw [sub_add_cancel] at res
  exact res.trans (by linarith)
end Chart

namespace Chart
variable (d : Chart G)

def rare (D : ℕ) (x : G) : Finset G :=
  if (d.nb x).card ≤ 2*D^4 then (d.nb x).image (x+·) else ∅

theorem few {D : ℕ} (bd : ∀ x, (d.N x).card ≤ D)
    {ε τ : ℝ} (ht : 0 ≤ τ) (he : τ ≤ ε) (sm : ε ≤ 1/100)
    (cv : d.Covers) (X : Finset G) (hx : X.card ≤ 5*D^4)
    (inc : ∀ x ∈ d.C, ¬d.High x → ¬d.Paid x → 2*D^4 < (d.nb x).card → x ∈ X) :
    ∃ R : Finset G, R.card ≤ 12*d.C.card*(D^4+1)+1 ∧
      TailCover d.A d.F d.highs R ε τ := by
  let Q := d.C.biUnion (d.rare D)
  have hq : Q.card ≤ d.C.card*(2*D^4) := by
    apply card_biUnion_le_card_mul
    intro x _
    unfold rare
    split
    · exact card_image_le.trans (by assumption)
    · simp
  let R := (d.base ∪ Q) ∪ pairs (X ×ˢ d.C)
  have bound : R.card ≤ 12*d.C.card*(D^4+1)+1 := by
    have hc : (pairs (X ×ˢ d.C)).card ≤ 5*D^4*d.C.card := by
      refine card_image_le.trans ?_
      rw [card_product]
      exact Nat.mul_le_mul_right _ hx
    refine (card_union_le _ _).trans (le_trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (d.base_count bd) hq)) hc) ?_)
    have p : D^2 ≤ D^4+1 := by nlinarith [sq_nonneg ((D:ℤ)^2-1)]
    nlinarith [Nat.mul_le_mul_left d.C.card p]
  refine ⟨R,bound,?_⟩
  have edgeCase (x h z : G) (az : d.At z x h) (e : (x,h) ∈ d.E)
      (hh : d.High h) :
      (∀ t : Turn G, t.Bounded → (∀ f ∈ d.F, |t.f f| ≤ τ) →
        (∀ v ∈ d.highs, |t.f v| ≤ ε) → |t.f z| ≤ 5*ε) ∨
      ∃ r ∈ R, ∀ t : Turn G, t.Bounded → (∀ f ∈ d.F, |t.f f| ≤ τ) →
        (∀ v ∈ d.highs, |t.f v| ≤ ε) → |t.f (z-r)| ≤ 103*τ := by
    have hl := (d.high_iff (d.vert (d.rev e))).mpr hh
    by_cases paid : x ∈ d.highs ∨ d.Paid x
    · exact Or.inl (d.old az paid hl (ht.trans he) he sm)
    right
    apply d.fine_cover ht z x h az
    by_cases low : (d.nb x).card ≤ 2*D^4
    · apply mem_union_left
      apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨x,d.vert e,?_⟩
      rw [rare, if_pos low]
      exact mem_image.mpr ⟨h,d.mem_nb.mpr e,rfl⟩
    · have vx := d.vert e
      have mem := inc x vx (fun hh' => paid (Or.inl ((d.high_iff vx).mpr hh')))
        (fun u => paid (Or.inr u)) (lt_of_not_ge low)
      exact mem_union_right _ (mem_image.mpr ⟨(x,h),mem_product.mpr ⟨mem,d.vert (d.rev e)⟩,rfl⟩)
  intro z hz
  have aa : d.At z (d.l z) (d.r z) := ⟨hz,samePair_refl _ _⟩
  rcases d.base_or_edge hz with mem|e
  · exact Or.inr (d.fine_cover ht _ _ _ aa (mem_union_left _ (mem_union_left _ mem)))
  · rcases cv e with u|u
    · exact edgeCase _ _ _ aa.symm (d.rev e) u
    · exact edgeCase _ _ _ aa e u

/-- Reduction after constructing the normalized decomposition. The
powers of D here are integer powers of a bound on closed neighbourhoods.
No asymptotic costs or unquantified precision losses occur in the statement. -/
theorem reduce {D : ℕ} (bd : ∀ x, (d.N x).card ≤ D)
    (sp : d.Split) {ε τ : ℝ} (ht : 0 ≤ τ) (he : τ ≤ ε) (sm : ε ≤ 1/100)
    (start : ∃ t : Turn G, ∀ f ∈ d.F, |t.f f| ≤ τ) :
    ∃ H R : Finset G, H.card^2 ≤ 16*d.A.card ∧
      R.card ≤ 12*d.C.card*(D^4+1)+1 ∧ TailCover d.A d.F H R ε τ := by
  classical
  by_cases small : d.E.card ≤ 8*D^2*d.C.card
  · let R := d.base ∪ pairs d.E
    have bd' : R.card ≤ 12*d.C.card*(D^4+1)+1 := by
      refine (card_union_le _ _).trans ((Nat.add_le_add (d.base_count bd)
        (show (pairs d.E).card ≤ _ from card_image_le.trans small)).trans ?_)
      have p : D^2 ≤ D^4+1 := by nlinarith [sq_nonneg ((D:ℤ)^2-1)]
      nlinarith [Nat.mul_le_mul_left d.C.card p]
    refine ⟨∅,R,by simp,bd',?_⟩
    intro z hz
    have mem : d.l z + d.r z ∈ R := by
      rcases d.base_or_edge hz with a|a
      · exact mem_union_left _ a
      · exact mem_union_right _ (mem_image.mpr ⟨(d.l z,d.r z),a,rfl⟩)
    exact Or.inr ⟨_,mem,fun _ _ hf _ => (hf _ (d.err _ hz)).trans (by linarith)⟩
  have big := le_of_not_ge small
  obtain ⟨t,sz⟩ := start
  have cv : d.Covers := fun e => d.high_cover bd big
    (d.crossing sp t (fun z hz => lt_of_le_of_lt (sz z hz) (by linarith))) e
  have hcount : d.highs.card^2 ≤ 16*d.A.card := by
    have epos : 0 < d.E.card := by omega
    exact (d.high_count epos).trans (by linarith [d.edges_le])
  let X := d.C.filter fun x => ¬d.High x ∧ ¬d.Paid x ∧ 2*D^4 < (d.nb x).card
  by_cases fewx : X.card ≤ 5*D^4
  · obtain ⟨R,hr,cov⟩ := d.few bd ht he sm cv X fewx
      (fun x hx a b c => mem_filter.mpr ⟨hx,a,b,c⟩)
    exact ⟨d.highs,R,hcount,hr,cov⟩
  have many := lt_of_not_ge fewx
  let R := d.base ∪ d.C
  have bd' : R.card ≤ 12*d.C.card*(D^4+1)+1 := by
    refine (card_union_le _ _).trans ((Nat.add_le_add_right (d.base_count bd) _).trans ?_)
    have p : D^2 ≤ D^4+1 := by nlinarith [sq_nonneg ((D:ℤ)^2-1)]
    nlinarith [Nat.mul_le_mul_left d.C.card p,Nat.zero_le (d.C.card * D^4)]
  refine ⟨d.highs,R,hcount,bd',?_⟩
  have useLow (z x h : G) (az : d.At z x h) (e : (x,h) ∈ d.E)
      (low : ¬d.High x) : ∃ r ∈ R, ∀ s : Turn G, s.Bounded →
      (∀ f ∈ d.F, |s.f f| ≤ τ) → (∀ v ∈ d.highs, |s.f v| ≤ ε) →
      |s.f (z-r)| ≤ 103*τ := by
    refine ⟨x,mem_union_right _ (d.vert e),?_⟩
    intro s std hf hh
    have test : d.Test s τ := ⟨std,hf,fun v hv => (hh v hv).trans sm⟩
    have max := d.high_phase_bound bd sp big many
      (fun a ha => (mem_filter.mp ha).2) test h
      (d.incident_iff.mpr ⟨(cv e).resolve_left low,x,e,low⟩)
    obtain ⟨a,b⟩ := abs_le.mp max
    obtain ⟨l,u⟩ := abs_le.mp (d.star_offset test (he.trans sm) cv low e az).1
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  intro z hz
  have aa : d.At z (d.l z) (d.r z) := ⟨hz,samePair_refl _ _⟩
  rcases d.base_or_edge hz with mem|e
  · exact Or.inr (d.fine_cover ht _ _ _ aa (mem_union_left _ mem))
  by_cases l : d.High (d.l z)
  · by_cases r : d.High (d.r z)
    · exact Or.inl (d.old aa (Or.inl ((d.high_iff (d.vert e)).mpr l))
        ((d.high_iff (d.vert (d.rev e))).mpr r) (ht.trans he) he sm)
    · exact Or.inr (useLow _ _ _ aa.symm (d.rev e) r)
  · exact Or.inr (useLow _ _ _ aa e l)
end Chart

#print axioms Chart.reduce

end Green27.Sparse

end

/- 10. Green27.SparsePetals -/
section

namespace Green27.Sparse
open Finset

namespace Petal

variable {I V : Type*} [DecidableEq I] [DecidableEq V]

def packing (F : Finset (Finset V)) (r : ℕ) :=
  ∃ P : Finset (Finset V), P ⊆ F ∧ r ≤ P.card ∧ Set.PairwiseDisjoint (P : Set (Finset V)) id

theorem transversal (F : Finset (Finset V)) {r b : ℕ}
    (ne : ∀ s ∈ F, s.Nonempty) (lim : ∀ s ∈ F, s.card ≤ b)
    (small : ¬packing F r) :
    ∃ D : Finset V, D.card ≤ r*b ∧ ∀ s ∈ F, ∃ v ∈ s, v ∈ D := by
  classical
  let cand := F.powerset.filter (fun t : Finset (Finset V) => Set.PairwiseDisjoint (↑t : Set (Finset V)) id)
  have ok : (∅ : Finset (Finset V)) ∈ cand := by simp [cand]
  obtain ⟨P,hp,top⟩ := cand.exists_max_image card ⟨_,ok⟩
  obtain ⟨sub,dis⟩ := mem_filter.mp hp
  rw [mem_powerset] at sub
  have low : P.card ≤ r := le_of_not_ge (fun h => small ⟨P,sub,h,dis⟩)
  refine ⟨P.biUnion id,(card_biUnion_le_card_mul P id b
    (fun s e => lim s (sub e))).trans (Nat.mul_le_mul_right b low),?_⟩
  intro s hs
  by_contra! h
  have out : s ∉ P := by
    intro hin
    obtain ⟨v,hv⟩ := ne s hs
    exact h v hv (mem_biUnion.mpr ⟨s,hin,hv⟩)
  have ds : ∀ a ∈ P, Disjoint s a := fun a ha =>
    disjoint_left.mpr fun v hv hw => h v hv (mem_biUnion.mpr ⟨a,ha,hw⟩)
  have mem : insert s P ∈ cand := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hs sub),?_⟩
    intro i hi j hj hij
    rcases mem_insert.mp hi with ei|hi' <;> rcases mem_insert.mp hj with ej|hj'
    · exact (hij (ei.trans ej.symm)).elim
    · rw [ei]; exact ds _ hj'
    · rw [ej]; exact (ds _ hi').symm
    · exact dis hi' hj' hij
  have htop := top _ mem
  rw [card_insert_of_notMem out] at htop
  omega

open scoped Classical

def agree (T : Finset I) (w v : I → V) := ∀ i ∈ T, w i = v i

noncomputable def family (F : Finset (I → V)) (R T : Finset I) (w : I → V) :=
  (F.filter (agree T w)).image (fun v => (R \ T).image v)

noncomputable def residual (F : Finset (I → V)) (R : Finset I) (r : ℕ) :=
  F.filter fun w => ∀ T : Finset I, T.Nonempty → T ⊂ R → ¬packing (family F R T w) r

noncomputable def reachable (F : Finset (I → V)) (R T : Finset I) (r : ℕ) (w : I → V) :=
  ((residual F R r).filter (agree T w)).biUnion (fun v => R.image v)

theorem reachable_size (F : Finset (I → V)) (R : Finset I) (r : ℕ)
    (small : R.card ≤ 8) (T : Finset I) (w : I → V)
    (hne : T.Nonempty) (sub : T ⊆ R) (l : ℕ) (num : R.card ≤ T.card + l)
    (rp : 1 ≤ r) :
    (reachable F R T r w).card ≤ 8*(64*r)^l := by
  induction l generalizing T w with
  | zero =>
    have eq : T = R := eq_of_subset_of_card_le sub (by omega)
    subst T
    have incl : reachable F R R r w ⊆ R.image w := by
      intro x hx
      obtain ⟨v,hv,hx⟩ := mem_biUnion.mp hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨i,hi,(mem_filter.mp hv).2 i hi⟩
    simpa using (card_le_card incl).trans (card_image_le.trans small)
  | succ l ih =>
    by_cases h : T = R
    · have h' := ih T w hne sub (by rw [h]; omega)
      exact h'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ l)))
    have proper : T ⊂ R := ⟨sub,fun rev => h (Subset.antisymm sub rev)⟩
    by_cases non : ((residual F R r).filter (agree T w)).Nonempty
    · obtain ⟨v,hv⟩ := non
      obtain ⟨hres,hagree⟩ := mem_filter.mp hv
      have lack := (mem_filter.mp hres).2 T hne proper
      have fl : family F R T w = family F R T v := by
        have eq : agree T w = agree T v := by
          funext u
          apply propext
          exact ⟨fun a i hi => (hagree i hi).symm.trans (a i hi),
            fun a i hi => (hagree i hi).trans (a i hi)⟩
        simp only [family,eq]
      rw [← fl] at lack
      have un : (R \ T).Nonempty := sdiff_nonempty.mpr proper.2
      have pos : ∀ s ∈ family F R T w, s.Nonempty := by
        intro s hs
        obtain ⟨z,_,rfl⟩ := mem_image.mp hs
        exact un.image z
      have bnd : ∀ s ∈ family F R T w, s.card ≤ 8 := by
        intro s hs
        obtain ⟨z,_,rfl⟩ := mem_image.mp hs
        exact card_image_le.trans ((card_le_card sdiff_subset).trans small)
      obtain ⟨D,hd,hit⟩ := transversal _ pos bnd lack
      let next := fun p : I × V =>
        reachable F R (insert p.1 T) r (Function.update w p.1 p.2)
      let J := (R \ T) ×ˢ D
      have incl : reachable F R T r w ⊆ J.biUnion next := by
        intro x hx
        obtain ⟨z,hz,hx'⟩ := mem_biUnion.mp hx
        obtain ⟨hr,ha⟩ := mem_filter.mp hz
        have mem : (R \ T).image z ∈ family F R T w :=
          mem_image.mpr ⟨z,mem_filter.mpr ⟨(mem_filter.mp hr).1,ha⟩,rfl⟩
        obtain ⟨y,hy,hyD⟩ := hit _ mem
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
        apply mem_biUnion.mpr
        refine ⟨(j,z j),mem_product.mpr ⟨hj,hyD⟩,?_⟩
        apply mem_biUnion.mpr
        refine ⟨z,mem_filter.mpr ⟨hr,?_⟩,hx'⟩
        intro i hi
        change Function.update w j (z j) i = z i
        by_cases e : i=j
        · simp [e]
        · rw [Function.update_of_ne e]
          exact ha i ((mem_insert.mp hi).resolve_left e)
      have hj : J.card ≤ 64*r := by
        rw [show J = _ from rfl, card_product]
        have fst : (R \ T).card ≤ 8 := (card_le_card sdiff_subset).trans small
        exact (Nat.mul_le_mul fst hd).trans (by omega)
      have step : ∀ p ∈ J, (next p).card ≤ 8*(64*r)^l := by
        intro p hp
        obtain ⟨hi,ho⟩ := mem_sdiff.mp (mem_product.mp hp).1
        apply ih _ _ (insert_nonempty _ _) (insert_subset hi sub)
        rw [card_insert_of_notMem ho]; omega
      exact (card_le_card incl).trans ((card_biUnion_le_card_mul J next _ step).trans
        ((Nat.mul_le_mul_right _ hj).trans (by rw [pow_succ]; exact le_of_eq (by ring))))
    · simp [reachable,not_nonempty_iff_eq_empty.mp non]

end Petal
#print axioms Petal.reachable_size

namespace Petal
variable {I V : Type*} [DecidableEq I] [DecidableEq V] [Fintype V] [Fintype I]
open scoped Classical

/-- All neighbours generated by a frozen collection of uncut rows. -/
noncomputable def raw (W : Finset I → Finset (I → V)) (r : ℕ) (x : V) : Finset V :=
  univ.biUnion (fun R : Finset I =>
    R.biUnion fun i => reachable (W R) R {i} r (fun _ => x))

theorem raw_spec (W : Finset I → Finset (I → V)) (r : ℕ) {x y : V} :
    y ∈ raw W r x ↔ ∃ R : Finset I, ∃ w ∈ residual (W R) R r,
     x ∈ R.image w ∧ y ∈ R.image w := by
  constructor
  · intro h
    obtain ⟨R,_,h⟩ := mem_biUnion.mp h
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp h
    obtain ⟨w,hw,hy⟩ := mem_biUnion.mp h
    obtain ⟨res,e⟩ := mem_filter.mp hw
    exact ⟨R,w,res,mem_image.mpr ⟨i,hi,(e _ (mem_singleton_self i)).symm⟩,hy⟩
  · rintro ⟨R,w,res,hx,hy⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    refine mem_biUnion.mpr ⟨R,mem_univ _,mem_biUnion.mpr
      ⟨i,hi,mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨res,?_⟩,hy⟩⟩⟩
    intro j hj
    rw [mem_singleton.mp hj]

def dstep (r : ℕ) := 256 * (8 * (8*(64*r)^7))

theorem raw_bound (w : Finset I → Finset (I → V)) {r : ℕ} (rp : 1 ≤ r)
    (n : Fintype.card I = 8) (x : V) : (raw w r x).card ≤ dstep r := by
  have h : (univ : Finset (Finset I)).card = 256 := by
    simp [Fintype.card_finset,n]
  let f := fun R : Finset I => R.biUnion fun i => reachable (w R) R {i} r (fun _ => x)
  refine (card_biUnion_le_card_mul univ f (8*(8*(64*r)^7)) ?_).trans (by rw [h]; exact le_rfl)
  intro R _
  have hR : R.card ≤ 8 := (card_le_univ R).trans_eq n
  refine (card_biUnion_le_card_mul R _ (8*(64*r)^7) ?_).trans (Nat.mul_le_mul_right _ hR)
  intro i hi
  apply reachable_size _ _ _ hR _ _ (singleton_nonempty i) (singleton_subset_iff.mpr hi) 7 _ rp
  simpa

def complexity (s : ℕ) := 256 * (256 * s^8)

/-- One simultaneous sample for every large packing and every word. -/
theorem sample (W : Finset I → Finset (I → V)) {r q : ℕ}
    (n : Fintype.card I = 8) (pos : 0 < q)
    (room : (complexity (Fintype.card V):ℝ)*q < Real.exp ((r:ℝ)/(q:ℝ)^8)) :
    ∃ B : Finset V, q*B.card ≤ Fintype.card V ∧
      ∀ R T : Finset I, ∀ w : I → V, packing (family (W R) R T w) r →
        ∃ v ∈ W R, agree T w v ∧ ∀ i ∈ R \ T, v i ∈ B := by
  classical
  let J := Finset I × Finset I × (I → V)
  let F := fun i : J => family (W i.1) i.1 i.2.1 i.2.2
  let active := (univ : Finset J).filter (fun i => packing (F i) r)
  have existsP : ∀ i ∈ active, ∃ P : Finset (Finset V), P ⊆ F i ∧ r ≤ P.card ∧
        Set.PairwiseDisjoint (P : Set (Finset V)) id := fun i hi => (mem_filter.mp hi).2
  choose! P hp using existsP
  have size : (active.card:ℝ)*q < Real.exp ((r:ℝ)/(q:ℝ)^8) := by
    apply lt_of_le_of_lt _ room
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    have eq : Fintype.card J = complexity (Fintype.card V) := by
      simp [J,complexity,Fintype.card_finset,Fintype.card_fun,n]
    exact_mod_cast (card_le_univ active).trans_eq eq
  have lim : ∀ i ∈ active, ∀ s ∈ P i, s.card ≤ 8 ∧ s ⊆ (univ : Finset V) := by
    intro i hi s hs
    obtain ⟨v,_,rfl⟩ := mem_image.mp ((hp i hi).1 hs)
    exact ⟨card_image_le.trans ((card_le_univ _).trans_eq n),subset_univ _⟩
  obtain ⟨B,_,sB,hit⟩ := Selection.hit univ active P pos
    (fun i hi => (hp _ hi).2.1) (fun i hi => (hp _ hi).2.2) lim size
  refine ⟨B,by simpa using sB,?_⟩
  intro R T w packed
  let i : J := (R,T,w)
  have hi : i ∈ active := mem_filter.mpr ⟨mem_univ _,packed⟩
  obtain ⟨s,hs,sub⟩ := hit i hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ((hp i hi).1 hs)
  exact ⟨v,(mem_filter.mp hv).1,(mem_filter.mp hv).2,
    fun j hj => sub (mem_image_of_mem v hj)⟩
end Petal
#print axioms Petal.raw_bound
#print axioms Petal.sample

end Green27.Sparse

end

/- 11. Green27.SparseSplit -/
section

namespace Green27.Sparse
open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace Turn
variable (t : Turn G)

theorem tri (std : t.Bounded) (x y : G) : |t.f (x+y)| ≤ |t.f x| + |t.f y| := by
  rcases lt_or_ge (|t.f x| + |t.f y|) (1/2) with e|e
  · exact t.short_add std le_rfl le_rfl e
  · exact (std _).trans e

theorem neg_le (std : t.Bounded) (x : G) : |t.f (-x)| ≤ |t.f x| := by
  rcases lt_or_ge |t.f x| (1/2) with e|e
  · obtain ⟨z,h⟩ := t.add (-x) x
    rw [neg_add_cancel,t.zero] at h
    obtain ⟨l,r⟩ := abs_le.mp (std (-x))
    obtain ⟨s,u⟩ := abs_lt.mp e
    have a : (-1:ℝ) < (z:ℝ) := by linarith
    have b : (z:ℝ) < 1 := by linarith
    have a' : (-1:ℤ) < z := by exact_mod_cast a
    have b' : z < (1:ℤ) := by exact_mod_cast b
    rw [show z=0 by omega, Int.cast_zero] at h
    rw [show t.f (-x) = -t.f x by linarith, abs_neg]
  · exact (std _).trans e

theorem sub (std : t.Bounded) (x y : G) : |t.f (x-y)| ≤ |t.f x| + |t.f y| := by
  rw [sub_eq_add_neg]
  exact (t.tri std _ _).trans (add_le_add le_rfl (t.neg_le std y))

theorem triangle_sum (std : t.Bounded) {I : Type*} (u : I → G) (T : Finset I) :
    |t.f (∑ i ∈ T, u i)| ≤ ∑ i ∈ T, |t.f (u i)| := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [t.zero]
  | @insert a T h ih =>
    rw [sum_insert h,sum_insert h]
    exact (t.tri std _ _).trans (add_le_add le_rfl ih)

def Small (S : Finset G) (r : ℝ) : Prop := ∀ f ∈ S, |t.f f| ≤ r

end Turn

/-- Cut a finite set into a partition encoded by integer colours. -/
def Divides {I : Type*} (R : Finset I) (good : Finset I → Prop) :=
  ∃ tag : I → ℕ, ∀ k : ℕ, good (R.filter fun i => tag i = k)

namespace Divides
variable {I : Type*} [DecidableEq I] {R T : Finset I} {good : Finset I → Prop}

theorem single (g : good R) (z : good ∅) : Divides R good := by
  refine ⟨fun _ => 0,fun k => ?_⟩
  by_cases e : 0=k
  · simpa [e.symm] using g
  · simpa [e] using z

theorem glue (sub : T ⊆ R) (u : Divides T good) (v : Divides (R \ T) good) :
    Divides R good := by
  obtain ⟨l,hl⟩ := u
  obtain ⟨r,hr⟩ := v
  let f (i : I) := if i ∈ T then 2*l i else 2*r i+1
  refine ⟨f,fun k => ?_⟩
  by_cases even : k%2 = 0
  · have eq : R.filter (fun i => f i=k) = T.filter (fun i => l i=k/2) := by
      ext i
      by_cases h : i ∈ T
      · simp [f,h,sub h]; omega
      · simp [f,h]; omega
    rw [eq]
    exact hl _
  · have eq : R.filter (fun i => f i=k) = (R \ T).filter (fun i => r i=k/2) := by
      ext i
      by_cases h : i ∈ T
      · simp [f,h]; omega
      · simp [f,h]; omega
    rw [eq]
    exact hr _

theorem weaken {g' : Finset I → Prop} (h : Divides R good)
    (incl : ∀ S, good S → g' S) : Divides R g' := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f,fun k => incl _ (hf k)⟩
end Divides

namespace Split
variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
open scoped Classical

def mass (w : I → V) (f : I → V → G) (T : Finset I) := ∑ i ∈ T, f i (w i)

variable (label : V → G) (f : I → V → G)

def Good (N : V → Finset V) (F : Finset G) (w : I → V) (T : Finset I) :=
  mass w f T ∈ F ∧ ∀ i ∈ T, ∀ j ∈ T, w j ∈ N (w i)

noncomputable def layer (F : Finset G) (R : Finset I) :=
  univ.filter (fun w : I → V => mass w f R ∈ F)

noncomputable def enlarge [Fintype G] (F : Finset G) (S : Finset V) :=
  univ.filter (fun x : G => ∀ t : Turn G, t.Bounded → ∀ δ : ℝ, 0 ≤ δ →
     t.Small F δ → (∀ v ∈ S, |t.f (label v)| ≤ δ) → |t.f x| ≤ 10*δ)

theorem sub_enlarge [Fintype G] (F : Finset G) (S : Finset V) :
    F ⊆ enlarge label F S := by
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _,fun t _ δ hδ sm _ => (sm _ hz).trans (by linarith)⟩

theorem split_cost [Fintype G] (bound : ∀ i v, ∀ t : Turn G, t.Bounded →
    |t.f (f i v)| ≤ |t.f (label v)|)
    (n : Fintype.card I = 8) {F : Finset G} {S : Finset V}
    {w v : I → V} {T R : Finset I} (sub : T ⊆ R)
    (hw : mass w f R ∈ F) (hv : mass v f R ∈ F) (eq : Petal.agree T w v)
    (hit : ∀ i ∈ R \ T, v i ∈ S) :
    mass w f T ∈ enlarge label F S ∧ mass w f (R \ T) ∈ enlarge label F S := by
  have sums (a : I → V) : mass a f (R \ T) + mass a f T = mass a f R :=
    sum_sdiff sub
  have id : mass w f T = mass v f T :=
    sum_congr rfl fun i hi => by rw [eq i hi]
  have upper (t : Turn G) (std : t.Bounded) (δ : ℝ) (pos : 0 ≤ δ)
      (sm : t.Small F δ) (loc : ∀ a ∈ S, |t.f (label a)| ≤ δ) :
      |t.f (mass w f T)| ≤ 9*δ := by
    have h : |t.f (mass v f (R \ T))| ≤ 8*δ := by
      have hcard : ((R \ T).card:ℝ) ≤ 8 := by exact_mod_cast (card_le_univ _).trans_eq n
      refine (t.triangle_sum std (fun i => f i (v i)) _).trans ?_
      refine (sum_le_sum (g:=fun _ => δ)
        (fun i hi => (bound _ _ t std).trans (loc _ (hit i hi)))).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard pos
    rw [id,show mass v f T = mass v f R - mass v f (R \ T) by rw [← sums v]; abel]
    exact (t.sub std _ _).trans (by linarith [sm _ hv])
  refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  · intro t std δ pos sm loc
    linarith [upper t std δ pos sm loc]
  · intro t std δ pos sm loc
    rw [show mass w f (R \ T) = mass w f R - mass w f T by rw [← sums w]; abel]
    exact (t.sub std _ _).trans (by linarith [sm _ hw,upper t std δ pos sm loc])

end Split

namespace Split
variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    [Fintype G]
open scoped Classical

/-- The layer number bounds the number of positions, even with repetitions.
Eight levels suffice. The small set and graph work simultaneously for every
row with the indicated signed mass. -/
theorem split_all (label : V → G) (f : I → V → G)
    (bound : ∀ i v, ∀ t : Turn G, t.Bounded → |t.f (f i v)| ≤ |t.f (label v)|)
    (n : Fintype.card I = 8) {q r : ℕ} (pos : 0 < q) (rp : 1 ≤ r)
    (room : (Petal.complexity (Fintype.card V):ℝ)*q < Real.exp ((r:ℝ)/(q:ℝ)^8))
    (d : ℕ) (F : Finset G) (zero : 0 ∈ F) :
    ∃ (S : Finset V) (N : V → Finset V) (E : Finset G),
      q*S.card ≤ d*Fintype.card V ∧ F ⊆ E ∧
      (∀ x, x ∈ N x ∧ (N x).card ≤ 1+d*Petal.dstep r) ∧
      (∀ x y, y ∈ N x → x ∈ N y) ∧
      (∀ t : Turn G, t.Bounded → ∀ δ : ℝ, 0 ≤ δ → t.Small F δ →
        (∀ v ∈ S, |t.f (label v)| ≤ δ) → t.Small E (10^d*δ)) ∧
      ∀ w : I → V, ∀ R : Finset I, R.card ≤ d → mass w f R ∈ F →
        Divides R (Good f N E w) := by
  induction d generalizing F with
  | zero =>
    refine ⟨∅,fun x => {x},F,by simp,Subset.rfl,by simp,?_,?_,?_⟩
    · simp [eq_comm]
    · intro t std δ _ sm _
      simpa using sm
    · intro w R hR h
      have eq := card_eq_zero.mp (by omega : R.card = 0)
      subst R
      apply Divides.single <;> simp [Good,mass,zero]
  | succ d ih =>
    obtain ⟨B,hB,hit⟩ := Petal.sample (layer f F) n pos room
    let E₀ := enlarge label F B
    have incl : F ⊆ E₀ := sub_enlarge label F B
    obtain ⟨S,N,E,cost,sub,self,sym,estimate,rec⟩ := ih E₀ (incl zero)
    let V₀ := Petal.raw (layer f F) r
    let M := fun v => N v ∪ V₀ v
    refine ⟨B ∪ S,M,E,?_,incl.trans sub,?_,?_,?_,?_⟩
    · refine (Nat.mul_le_mul_left q (card_union_le _ _)).trans ?_
      rw [mul_add,add_mul,one_mul,add_comm (q*B.card)]
      exact Nat.add_le_add cost hB
    · intro x
      refine ⟨mem_union_left _ (self x).1,?_⟩
      refine (card_union_le _ _).trans ((Nat.add_le_add (self x).2
        (Petal.raw_bound (layer f F) rp n x)).trans ?_)
      rw [add_mul,one_mul,add_assoc]
    · intro x y hy
      rcases mem_union.mp hy with h|h
      · exact mem_union_left _ (sym x y h)
      · obtain ⟨R,w,a,b,c⟩ := (Petal.raw_spec _ _).mp h
        exact mem_union_right _ ((Petal.raw_spec _ _).mpr ⟨R,w,a,c,b⟩)
    · intro t std δ posδ sm loc
      have te : t.Small E₀ (10*δ) := by
        intro z hz
        exact (mem_filter.mp hz).2 t std δ posδ sm (fun v hv => loc _ (mem_union_left _ hv))
      rw [pow_succ,mul_assoc]
      exact estimate t std _ (by linarith) te (fun v hv =>
        (loc _ (mem_union_right _ hv)).trans (by linarith))
    · intro w R hR good
      have restart (T : Finset I) (small : T.card ≤ d) (cost : mass w f T ∈ E₀) :
          Divides T (Good f M E w) :=
        (rec w T small cost).weaken (fun _ h => ⟨h.1,fun i hi j hj =>
          mem_union_left _ (h.2 i hi j hj)⟩)
      by_cases packing : ∃ T, (T : Finset I).Nonempty ∧ T ⊂ R ∧
          Petal.packing (Petal.family (layer f F R) R T w) r
      · obtain ⟨T,ne,proper,hpack⟩ := packing
        obtain ⟨v,hv,eq,hits⟩ := hit R T w hpack
        obtain ⟨l,u⟩ := split_cost label f bound n proper.1 good (mem_filter.mp hv).2 eq hits
        have ht := card_lt_card proper
        have hp := card_pos.mpr ne
        have hs := card_sdiff_add_card_eq_card proper.1
        exact Divides.glue proper.1 (restart T (by omega) l) (restart _ (by omega) u)
      · have rem : w ∈ Petal.residual (layer f F R) R r := by
          simp only [Petal.residual,layer,mem_filter,mem_univ,true_and]
          exact ⟨good,fun T ne pr pack => packing ⟨T,ne,pr,pack⟩⟩
        apply Divides.single
        · refine ⟨sub (incl good),fun i hi j hj => mem_union_right _ ?_⟩
          exact (Petal.raw_spec _ _).mpr ⟨R,w,rem,mem_image_of_mem w hi,mem_image_of_mem w hj⟩
        · simp [Good,mass,sub (incl zero)]
end Split
#print axioms Split.split_all

end Green27.Sparse

end

/- 12. Green27.SparseClasses -/
section

namespace Green27.Sparse
open Finset

namespace Classify

open scoped Classical
variable {G V : Type*} [AddCommGroup G] [DecidableEq G] [Fintype V] [DecidableEq V]

/-- The relation may identify more labels than just those explicitly
paired in a piece. This only needs membership in the given fine set. -/
def link (f : V → G) (E : Finset G) (x y : V) : Prop :=
  f x-f y ∈ E ∨ f y-f x ∈ E

variable (f : V → G) (E : Finset G)

noncomputable def comp (x : V) :=
  univ.filter (Relation.ReflTransGen (link f E) x)

@[simp] theorem mem_comp {x y : V} :
    y ∈ comp f E x ↔ Relation.ReflTransGen (link f E) x y := by simp [comp]

theorem self (x : V) : x ∈ comp f E x := (mem_comp _ _).mpr .refl

theorem comp_eq {x y : V} (h : y ∈ comp f E x) : comp f E x = comp f E y := by
  letI : Std.Symm (link f E) := ⟨fun _ _ e => Or.symm e⟩
  have hy := (mem_comp _ _).mp h
  have hx := Relation.ReflTransGen.symmetric.symm _ _ hy
  ext a
  rw [mem_comp,mem_comp]
  exact ⟨fun e => hx.trans e,fun e => hy.trans e⟩

def close (r : ℕ) (x y : V) : Prop :=
  ∀ t : Turn G, t.Bounded → ∀ δ : ℝ, 0 ≤ δ → t.Small E δ →
    |t.f (f x-f y)| ≤ r*δ

noncomputable def ball (r : ℕ) (x : V) :=
  univ.filter (close f E r x)

@[simp] theorem mem_ball {r : ℕ} {x y : V} :
    y ∈ ball f E r x ↔ close f E r x y := by simp [ball]

theorem same (r : ℕ) (x : V) : close f E r x x := by
  intro t _ δ pos _
  rw [sub_self,t.zero,abs_zero]; positivity

theorem reverse {r : ℕ} {x y : V} (a : close f E r x y) : close f E r y x := by
  intro t std δ pos sm
  rw [← neg_sub]
  exact (t.neg_le std _).trans (a t std δ pos sm)

theorem plus {s r : ℕ} {x y z : V} (a : close f E r x y) (b : close f E s y z) :
    close f E (r+s) x z := by
  intro t std δ pos sm
  rw [← sub_add_sub_cancel (f x) (f y) (f z),Nat.cast_add,add_mul]
  exact (t.tri std _ _).trans (add_le_add (a t std δ pos sm) (b t std δ pos sm))

theorem step {x y : V} (h : link f E x y) : close f E 1 x y := by
  rcases h with h|h
  · intro t _ δ _ sm; simpa using sm _ h
  · apply reverse; intro t _ δ _ sm; simpa using sm _ h

theorem mono (x : V) (r : ℕ) : ball f E r x ⊆ ball f E (r+1) x := by
  intro y hy
  exact (mem_ball _ _).mpr (plus f E ((mem_ball _ _).mp hy) (same f E 1 y))

/-- The component restriction is essential. A different component can also
have small lift difference. -/
noncomputable def B (r : ℕ) (x : V) := ball f E r x ∩ comp f E x

theorem growB (x : V) (r : ℕ) :
    comp f E x ⊆ B f E r x ∨ r < (B f E r x).card := by
  have hmono (j : ℕ) : B f E j x ⊆ B f E (j+1) x := fun _ h =>
    mem_inter.mpr ⟨mono f E x j (mem_inter.mp h).1,(mem_inter.mp h).2⟩
  induction r with
  | zero => exact Or.inr (card_pos.mpr ⟨x,mem_inter.mpr
      ⟨(mem_ball _ _).mpr (same _ _ _ _),self _ _ _⟩⟩)
  | succ r ih =>
    rcases ih with h|h
    · exact Or.inl (h.trans (hmono r))
    by_cases hs : B f E (r+1) x ⊆ B f E r x
    · left
      intro y hy
      have path := (mem_comp _ _).mp hy
      apply hmono
      clear h hy
      induction path with
      | refl => exact mem_inter.mpr ⟨(mem_ball _ _).mpr (same _ _ _ _),self _ _ _⟩
      | tail _ e ih =>
        apply hs
        refine mem_inter.mpr ⟨(mem_ball _ _).mpr
          (plus f E ((mem_ball _ _).mp (mem_inter.mp ih).1) (step f E e)), ?_⟩
        exact (mem_comp _ _).mpr (((mem_comp _ _).mp (mem_inter.mp ih).2).tail e)
    · exact Or.inr (Nat.lt_of_le_of_lt h (card_lt_card ⟨hmono r,hs⟩))

end Classify
#print axioms Classify.growB

namespace Classify
open scoped Classical
variable {G V : Type*} [AddCommGroup G] [DecidableEq G] [Fintype V] [DecidableEq V]
variable (f : V → G) (E : Finset G)
theorem pack (q : ℕ) :
    ∃ S : Finset V, q*S.card ≤ Fintype.card V ∧ ∀ x, q < (comp f E x).card →
      ∃ y ∈ S, close f E (q+q) x y := by
  let big := univ.filter (fun x => q < (comp f E x).card)
  let cand := big.powerset.filter fun s : Finset V =>
    Set.PairwiseDisjoint (s : Set V) (B f E q)
  have ok : ∅ ∈ cand := by simp [cand]
  obtain ⟨S,hS,top⟩ := cand.exists_max_image card ⟨∅,ok⟩
  obtain ⟨sub,dis⟩ := mem_filter.mp hS
  rw [mem_powerset] at sub
  have lb (x : V) (hx : x ∈ big) : q < (B f E q x).card := by
    rcases growB f E x q with c|c
    · exact lt_of_lt_of_le (mem_filter.mp hx).2 (card_le_card c)
    · exact c
  refine ⟨S,?_,?_⟩
  · calc
      _ = ∑ _x ∈ S, q := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ S, (B f E q x).card := sum_le_sum (fun x hx => (lb x (sub hx)).le)
      _ = _ := (card_biUnion dis).symm
      _ ≤ _ := card_le_univ _
  · intro x hx
    by_cases xS : x ∈ S
    · exact ⟨x,xS,same _ _ _ _⟩
    by_contra! fail
    have ds (i : V) (hi : i ∈ S) : Disjoint (B f E q x) (B f E q i) := by
      refine disjoint_left.mpr ?_
      intro w hw hw'
      exact fail i hi (plus f E ((mem_ball _ _).mp (mem_inter.mp hw).1)
        (reverse f E ((mem_ball _ _).mp (mem_inter.mp hw').1)))
    have add : insert x S ∈ cand := by
      refine mem_filter.mpr ⟨mem_powerset.mpr
        (insert_subset (mem_filter.mpr ⟨mem_univ _,hx⟩) sub),?_⟩
      intro i hi j hj ij
      rcases mem_insert.mp hi with a|a <;> rcases mem_insert.mp hj with b|b
      · exact (ij (a.trans b.symm)).elim
      · rw [a]; exact ds j b
      · rw [b]; exact (ds i a).symm
      · exact dis a b ij
    have c := top _ add
    rw [card_insert_of_notMem xS] at c
    omega

noncomputable def chooseOne (s : Finset V) (h : s.Nonempty) : V := Classical.choose h

noncomputable def root (x : V) : V := chooseOne (comp f E x) ⟨x,self _ _ _⟩

theorem root_mem (x : V) : root f E x ∈ comp f E x :=
  Classical.choose_spec (show (comp f E x).Nonempty from ⟨x,self _ _ _⟩)

noncomputable def tag (q : ℕ) (x : V) : G :=
  if (comp f E x).card ≤ q ∧ (∀ v ∈ comp f E x, f v ∉ E) then f (root f E x) else 0

theorem tag_eq (q : ℕ) {x y : V} (e : f x - f y ∈ E) :
    tag f E q x = tag f E q y := by
  have c := comp_eq f E ((mem_comp f E).mpr (.single (Or.inl e : link f E x y)))
  have re : root f E x = root f E y := by
    unfold root
    congr 1
  unfold tag
  simp only [re,c]

theorem killed (q : ℕ) {x : V} (e : f x ∈ E) : tag f E q x = 0 := by
  apply if_neg
  exact fun h => h.2 x (self _ _ _) e

theorem fibre (inj : Function.Injective f) (q : ℕ) {u : G} (nz : u ≠ 0) :
    (univ.filter (fun v => tag f E q v = u)).card ≤ q := by
  classical
  let Z := univ.filter (fun v => tag f E q v = u)
  have good (x : V) (hx : x ∈ Z) : (comp f E x).card ≤ q ∧ f (root f E x) = u := by
    have e : tag f E q x = u := (mem_filter.mp hx).2
    unfold tag at e
    split at e
    · exact ⟨(by assumption : (comp f E x).card ≤ q ∧
          (∀ v ∈ comp f E x, f v ∉ E)).1,e⟩
    · exact (nz e.symm).elim
  by_cases h : Z.Nonempty
  · obtain ⟨x,hx⟩ := h
    refine le_trans (card_le_card (s:=Z) (t:=comp f E x) ?_) (good _ hx).1
    intro y hy
    have eq := inj ((good _ hx).2.trans (good _ hy).2.symm)
    have ce : comp f E x = comp f E y := by
      rw [comp_eq f E (root_mem f E x),comp_eq f E (root_mem f E y),eq]
    rw [ce]
    exact self _ _ _
  · change Z.card ≤ q
    simp [not_nonempty_iff_eq_empty.mp h]

theorem tag_control (q : ℕ) :
    ∃ S : Finset V, q*S.card ≤ Fintype.card V ∧
    ∀ t : Turn G, t.Bounded → ∀ δ : ℝ, 0 ≤ δ → t.Small E δ →
      (∀ v ∈ S, |t.f (f v)| ≤ δ) → ∀ x, |t.f (f x-tag f E q x)| ≤ (2*q+1:ℝ)*δ := by
  obtain ⟨S,hS,cov⟩ := pack f E q
  refine ⟨S,hS,?_⟩
  intro t std δ pos sm hB x
  by_cases small : (comp f E x).card ≤ q
  · have sub : comp f E x ⊆ B f E q x := by
      rcases growB f E x q with e|e
      · exact e
      have inc : B f E q x ⊆ comp f E x := fun _ h => (mem_inter.mp h).2
      exact (not_lt.mpr ((card_le_card inc).trans small) e).elim
    have near (v : V) (hv : v ∈ comp f E x) :=
      (mem_ball _ _).mp (mem_inter.mp (sub hv)).1 t std δ pos sm
    by_cases ok : ∀ v ∈ comp f E x, f v ∉ E
    · rw [tag,if_pos ⟨small,ok⟩]
      nlinarith [near _ (root_mem f E x),Nat.cast_nonneg (α:=ℝ) q]
    push Not at ok
    obtain ⟨v,hv,h⟩ := ok
    rw [tag,if_neg (fun e => e.2 v hv h)]
    have b := t.tri std (f x-f v) (f v)
    rw [sub_add_cancel] at b
    rw [sub_zero]
    nlinarith [near _ hv,sm _ h,Nat.cast_nonneg (α:=ℝ) q]
  · obtain ⟨v,hv,h⟩ := cov x (lt_of_not_ge small)
    have a := h t std δ pos sm
    rw [Nat.cast_add] at a
    have b := t.tri std (f x-f v) (f v)
    rw [sub_add_cancel] at b
    rw [tag,if_neg (fun e => small e.1),sub_zero]
    nlinarith [hB _ hv]
end Classify
#print axioms Classify.tag_control
#print axioms Classify.fibre

end Green27.Sparse

end

/- 13. Green27.SparseNormalize -/
section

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

end

/- 14. Green27.SparseGreedy -/
section

namespace Green27.Sparse
open Finset

namespace Greedy
variable {V : Type*} [DecidableEq V]

open scoped Classical

theorem cardif {I : Type*} (s : Finset I) (q : I → Prop) [DecidablePred q] :
    (s.filter q).card = ∑ i ∈ s, if q i then 1 else 0 := by
  rw [← sum_filter]; simp

theorem double_count {I : Type*} (A : Finset I) (B : Finset V) (p : I → V → Prop) [∀ i j, Decidable (p i j)] :
    (∑ i ∈ A, (B.filter (p i)).card) =
      ∑ j ∈ B, (A.filter (fun i => p i j)).card := by
  simp_rw [cardif]
  rw [sum_comm]

theorem incidence {I : Type*} (A : Finset I) (B : Finset V) (p : I → V → Prop) [∀ i j, Decidable (p i j)]
    {m n : ℕ} (ne : B.Nonempty)
    (many : B.card * m ≤ n * ∑ i ∈ A, (B.filter (p i)).card) :
    ∃ j ∈ B, m ≤ n * (A.filter fun i => p i j).card := by
  rw [double_count, mul_sum] at many
  apply exists_le_of_sum_le (f:=fun _ => m) ne
  simpa using many

def entries (f : V → V → V) (J : Finset V) (i : V) := (J.erase i).image (f i)

theorem grow {f : V → V → V} {J : Finset V} {i j : V}
    (ne : j ≠ i) (fresh : f i j ∉ entries f J i) :
    (entries f (insert j J) i).card = (entries f J i).card+1 := by
  unfold entries at *
  rw [erase_insert_of_ne ne,image_insert,card_insert_of_notMem fresh]

theorem columns (A : Finset V) (f : V → V → V) (m : ℕ) (ne : A.Nonempty)
    (wide : ∀ i ∈ A, ∀ W : Finset V, W.card ≤ m →
      A.card ≤ 2*(A.filter (fun j => j ≠ i ∧ f i j ∉ W)).card) :
    ∃ J ⊆ A, J.card ≤ m ∧ A.card*m ≤ 2*∑ i ∈ A, (entries f J i).card := by
  induction m with
  | zero => exact ⟨∅,empty_subset _,by simp⟩
  | succ m ih =>
    obtain ⟨J,sub,hj,total⟩ := ih (fun i hi W h => wide i hi W (by omega))
    let p := fun i j => j ≠ i ∧ f i j ∉ entries f J i
    have many : A.card*A.card ≤ 2*∑ i ∈ A, (A.filter (p i)).card := by
      rw [mul_sum]
      have h := sum_le_sum (s:=A) (f:=fun _ => A.card) (g:=fun i => 2*(A.filter (p i)).card)
        (fun i hi => wide i hi _ (card_image_le.trans
          ((card_le_card (erase_subset i J)).trans (by omega))))
      simpa using h
    obtain ⟨j,hA,col⟩ := incidence A A p ne many
    have diff : (∑ i ∈ A, (entries f J i).card) +
        (A.filter fun i => p i j).card ≤ ∑ i ∈ A, (entries f (insert j J) i).card := by
      have aux : (A.filter fun i => p i j).card = ∑ i ∈ A, if p i j then 1 else 0 :=
        cardif _ _
      rw [aux,← sum_add_distrib]
      refine sum_le_sum (fun i _ => ?_)
      by_cases h : p i j
      · rw [if_pos h, grow h.1 h.2]
      rw [if_neg h,add_zero]
      exact card_le_card (image_mono (f i) (erase_subset_erase i (subset_insert j J)))
    refine ⟨insert j J, insert_subset hA sub, (card_insert_le _ _).trans (by omega), ?_⟩
    rw [Nat.mul_succ]
    omega

end Greedy
#print axioms Greedy.columns

namespace Greedy
variable {V : Type*} [DecidableEq V]

theorem joint (S K : Finset V) (sym : V → V → V) (hit : Finset V → Finset V)
    (m : ℕ) (mp : 0 < m) (sz : 4 ≤ S.card) (cap : K.card ≤ m^2)
    (valid : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → sym i j ∈ K)
    (left : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → ∀ M, j ∈ M → sym i j ∈ M → i ∈ hit M)
    (right : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → ∀ M, i ∈ M → sym i j ∈ M → j ∈ hit M) :
    ∃ M : Finset V, M.card ≤ 5*m ∧ S.card ≤ 4*(hit M).card := by
  by_contra! bad
  have wide : ∀ i ∈ S, ∀ W : Finset V, W.card ≤ m →
      S.card ≤ 2*(S.filter fun j => j ≠ i ∧ sym i j ∉ W).card := by
    intro i hi W hw
    let A := S.filter fun j => j ≠ i ∧ sym i j ∉ W
    have h : S ⊆ A ∪ insert i (hit (insert i W)) := by
      intro j hj
      by_cases eq : j=i
      · exact mem_union_right _ (mem_insert.mpr (Or.inl eq))
      by_cases he : sym i j ∈ W
      · exact mem_union_right _ (mem_insert_of_mem
          (right i hi j hj eq _ (mem_insert_self _ _) (mem_insert_of_mem he)))
      exact mem_union_left _ (mem_filter.mpr ⟨hj,eq,he⟩)
    have b := bad (insert i W) ((card_insert_le _ _).trans (by omega))
    have le := (card_le_card h).trans (card_union_le _ _)
    have li := card_insert_le i (hit (insert i W))
    change _ ≤ 2*A.card
    omega
  have ne : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨J,sub,sj,tot⟩ := columns S sym m ne wide
  let W := entries sym J
  have sizeW (i) : (W i).card ≤ m := card_image_le.trans ((card_le_card (erase_subset _ _)).trans sj)
  have inK (i) (hi : i ∈ S) : W i ⊆ K := by
    intro u hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    exact valid i hi j (sub (mem_erase.mp hj).2) (mem_erase.mp hj).1
  have kne : K.Nonempty := by
    by_contra e
    have z (i) (hi : i ∈ S) : (W i).card=0 := by
      have hh := card_le_card (inK i hi)
      rw [not_nonempty_iff_eq_empty.mp e,card_empty] at hh
      omega
    have zz := sum_eq_zero z
    change S.card*m ≤ 2*∑ i ∈ S, (W i).card at tot
    rw [zz] at tot
    nlinarith
  let good (B : Finset V) := S.filter (fun i => ¬Disjoint (W i) B)
  have bound (B : Finset V) (hb : B.card ≤ 4*m) : 4*(good B).card < S.card := by
    have inc : good B ⊆ hit (J ∪ B) := by
      intro i hi
      obtain ⟨hiS,h⟩ := mem_filter.mp hi
      obtain ⟨u,hu,hb⟩ := not_disjoint_iff.mp h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
      obtain ⟨ne,hj'⟩ := mem_erase.mp hj
      exact left i hiS j (sub hj') ne _ (mem_union_left _ hj') (mem_union_right _ hb)
    have b := bad (J ∪ B) ((card_union_le _ _).trans (by omega))
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card inc)) b
  have step (B : Finset V) (hb : B.card ≤ 4*m) :
      ∃ v ∈ K, S.card + 4*m*(good B).card ≤ 4*m*(good (insert v B)).card := by
    let U := S \ good B
    have rem : ∑ i ∈ good B, (W i).card ≤ (good B).card*m :=
      (sum_le_sum (s:=good B) (g:=fun _ => m) (fun i _ => sizeW i)).trans_eq (by simp)
    have part : (∑ i ∈ U, (W i).card) + (∑ i ∈ good B, (W i).card) =
        ∑ i ∈ S, (W i).card := sum_sdiff (filter_subset _ _)
    have enough : S.card*m ≤ 4*∑ i ∈ U, (W i).card := by
      have h := Nat.mul_le_mul_right m (bound B hb).le
      change S.card*m ≤ 2*∑ i ∈ S, (W i).card at tot
      nlinarith
    let rel := fun i v => v ∈ W i
    have eq : (∑ i ∈ U, (K.filter (rel i)).card) = ∑ i ∈ U, (W i).card := by
      apply sum_congr rfl
      intro i hi
      have incl := inK i (mem_sdiff.mp hi).1
      have f : K.filter (rel i) = W i := by
        ext v
        rw [mem_filter]
        exact ⟨fun e => e.2,fun e => ⟨incl e,e⟩⟩
      rw [f]
    have total : K.card * S.card ≤ (4*m)*∑ i ∈ U, (K.filter (rel i)).card := by
      rw [eq]
      nlinarith [Nat.mul_le_mul_right S.card cap,Nat.mul_le_mul_left m enough]
    obtain ⟨v,hv,hits⟩ := incidence U K rel kne total
    let Z := U.filter (fun i => rel i v)
    have more : Z ∪ good B ⊆ good (insert v B) := by
      intro i hi
      rcases mem_union.mp hi with hz|hg
      · obtain ⟨h1,h2⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨(mem_sdiff.mp h1).1,
          not_disjoint_iff.mpr ⟨v,h2,mem_insert_self _ _⟩⟩
      · obtain ⟨h1,h2⟩ := mem_filter.mp hg
        obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp h2
        exact mem_filter.mpr ⟨h1,not_disjoint_iff.mpr ⟨y,hy,mem_insert_of_mem hy'⟩⟩
    have dis : Disjoint Z (good B) := disjoint_left.mpr
      (fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).2)
    have c := card_le_card more
    rw [card_union_of_disjoint dis] at c
    refine ⟨v,hv,?_⟩
    change S.card ≤ 4*m*Z.card at hits
    nlinarith [Nat.mul_le_mul_left (4*m) c]
  have it (n : ℕ) (le : n ≤ 4*m) :
      ∃ B : Finset V, B.card ≤ n ∧ n*S.card ≤ 4*m*(good B).card := by
    induction n with
    | zero => exact ⟨∅,by simp⟩
    | succ n ih =>
      obtain ⟨B,hb,more⟩ := ih (by omega)
      obtain ⟨v,_,h⟩ := step B (hb.trans (by omega))
      exact ⟨insert v B,(card_insert_le _ _).trans (by omega),by rw [Nat.succ_mul]; omega⟩
  obtain ⟨B,hb,ach⟩ := it _ (le_refl (4*m))
  have c := Nat.le_of_mul_le_mul_left ach (by positivity)
  have d := bound B hb
  omega

end Greedy
#print axioms Greedy.joint

namespace Greedy
variable {V : Type*} [DecidableEq V]

/-- Select many simultaneous removals. A vertex with successor itself
means that it can be parked. -/
theorem remove_many [Nonempty V] (T : Finset V) (f : V → V) :
    ∃ S ⊆ T, T.card ≤ 3*S.card ∧ ∀ x ∈ S, f x = x ∨ f x ∉ S := by
  classical
  let good := fun S : Finset V => ∀ x ∈ S, f x = x ∨ f x ∉ S
  let K := T.powerset.filter good
  have e : ∅ ∈ K := by simp [K,good]
  obtain ⟨S,hS,top⟩ := K.exists_max_image card ⟨∅,e⟩
  obtain ⟨sub,g⟩ := mem_filter.mp hS
  rw [mem_powerset] at sub
  let R := T \ (S ∪ S.image f)
  have goes (x) (hx : x ∈ R) : f x ∈ S := by
    obtain ⟨hxT,n⟩ := mem_sdiff.mp hx
    rw [mem_union,not_or] at n
    by_contra no
    have yes : insert x S ∈ K := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset hxT sub),?_⟩
      intro y hy
      rw [mem_insert] at hy
      rcases hy with rfl|h
      · by_cases ex : f y=y
        · exact Or.inl ex
        exact Or.inr (by simp [ex,no])
      rcases g y h with same|diff
      · exact Or.inl same
      · exact Or.inr (fun he => n.2 (mem_image.mpr ⟨y,h,(mem_insert.mp he).resolve_right diff⟩))
    have hc := top _ yes
    rw [card_insert_of_notMem n.1] at hc
    omega
  have yes : R ∈ K := by
    refine mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,?_⟩
    exact fun x hx => Or.inr fun h =>
      (mem_sdiff.mp h).2 (mem_union_left _ (goes x hx))
  have ub := top _ yes
  have h1 : T ⊆ R ∪ (S ∪ S.image f) := by
    intro x hx
    by_cases e : x ∈ S ∪ S.image f
    · exact mem_union_right _ e
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,e⟩)
  refine ⟨S,sub,?_,g⟩
  have b := (card_le_card h1).trans (card_union_le _ _)
  have c := (card_union_le S (S.image f)).trans (Nat.add_le_add_left card_image_le S.card)
  omega
end Greedy
#print axioms Greedy.remove_many

end Green27.Sparse

end

/- 15. Green27.SparseRound -/
section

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

end

/- 16. FiniteSimultaneousApproximation -/
section

namespace Green27.FiniteSimultaneousApproximation

theorem same_bin_difference (p m x y : ℕ) (hp : 0<p)
    (heq : m*x/p=m*y/p) : (m : ℤ)*|((x : ℤ)-y)|<p := by
  have hx : (m*x)%p<p := Nat.mod_lt _ hp
  have hy : (m*y)%p<p := Nat.mod_lt _ hp
  have hx' : (((m*x)%p : ℕ) : ℤ)<p := by exact_mod_cast hx
  have hy' : (((m*y)%p : ℕ) : ℤ)<p := by exact_mod_cast hy
  have ex : (((m*x)%p : ℕ) : ℤ)+(p : ℤ)*((m*x/p : ℕ) : ℤ)=(m : ℤ)*x := by
    exact_mod_cast Nat.mod_add_div (m*x) p
  have ey : (((m*y)%p : ℕ) : ℤ)+(p : ℤ)*((m*y/p : ℕ) : ℤ)=(m : ℤ)*y := by
    exact_mod_cast Nat.mod_add_div (m*y) p
  rw [heq] at ex
  have hh : |(m : ℤ)*((x : ℤ)-y)|<p := by
    apply abs_lt.mpr
    constructor <;> nlinarith [Int.natCast_nonneg ((m*x)%p),Int.natCast_nonneg ((m*y)%p)]
  rwa [abs_mul,abs_of_nonneg (by positivity : (0 : ℤ)≤m)] at hh

/-- Finite-box simultaneous approximation, with an integer inequality and
an explicit nonzero multiplier. No primality or coprimality is required. -/
theorem exists_small_multiple {p : ℕ} [NeZero p]
    {ι : Type*} [Fintype ι] (c : ι → ZMod p) (m : ℕ) (hm : 0<m)
    (hsize : m^Fintype.card ι<p) :
    ∃ t : ZMod p, t≠0 ∧ ∃ l : ι → ℤ,
      (∀ i,(l i : ZMod p)=t*c i) ∧ (∀ i,(m : ℤ)*|l i|<p) := by
  classical
  have hp : 0<p := Nat.pos_of_ne_zero (NeZero.ne p)
  let box (t : ZMod p) (i : ι) : Fin m :=
    ⟨m*(t*c i).val/p,(Nat.div_lt_iff_lt_mul hp).mpr
      (Nat.mul_lt_mul_of_pos_left (t*c i).val_lt hm)⟩
  obtain ⟨x,y,hxy,hbox⟩ := Fintype.exists_ne_map_eq_of_card_lt box (by simpa using hsize)
  refine ⟨x-y,sub_ne_zero.mpr hxy,(fun i => ((x*c i).val : ℤ)-(y*c i).val),?_,?_⟩
  · intro i
    push_cast
    simp only [ZMod.natCast_zmod_val]
    ring
  · intro i
    have hb := congrArg Fin.val (congrFun hbox i)
    exact same_bin_difference p m (x*c i).val (y*c i).val hp hb

end Green27.FiniteSimultaneousApproximation

end

/- 17. Green27.SparseTurn -/
section

namespace Green27.Sparse
open Finset

namespace Field
variable {p : ℕ} [Fact p.Prime]

noncomputable def phase (h x : ZMod p) : ℝ := ((h*x).valMinAbs:ℝ)/p

noncomputable def turn (h : ZMod p) (hn : h ≠ 0) : Turn (ZMod p) where
  f := phase h
  inj := by
    intro a b eq
    unfold phase at eq
    have ep : (p:ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have t := (div_left_inj' ep).mp eq
    have t' : (h*a).valMinAbs=(h*b).valMinAbs := by exact_mod_cast t
    apply mul_left_cancel₀ hn
    simpa using congrArg (fun i : ℤ => (i:ZMod p)) t'
  zero := by simp [phase]
  add := by
    intro x y
    let d := (h*(x+y)).valMinAbs - (h*x).valMinAbs - (h*y).valMinAbs
    have z : (d : ZMod p) = 0 := by
      unfold d
      push_cast
      ring
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp z
    have real := congrArg (Int.cast : ℤ → ℝ) hk
    unfold d at real
    push_cast at real
    refine ⟨k,?_⟩
    unfold phase
    have ep : (p:ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    field_simp
    linarith

theorem bounded (h : ZMod p) (hn : h ≠ 0) : (turn h hn).Bounded := by
  intro x
  change |phase h x| ≤ 1/2
  unfold phase
  have ep : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [abs_div,abs_of_pos ep,div_le_iff₀ ep]
  have hb := ZMod.natAbs_valMinAbs_le (h*x)
  have num : 2*|(h*x).valMinAbs| ≤ (p:ℤ) := by
    rw [← Int.natCast_natAbs]; omega
  have real : 2*|((h*x).valMinAbs:ℝ)| ≤ (p:ℝ) := by exact_mod_cast num
  linarith

def bin (S : Finset (ZMod p)) (d : ℕ) (a : 0 < d) (h : ZMod p) (s : S) : Fin d :=
  ⟨d*(h*s.val).val/p,(Nat.div_lt_iff_lt_mul (Fact.out : p.Prime).pos).mpr
    (Nat.mul_lt_mul_of_pos_left (h*s.val).val_lt a)⟩

theorem same {S : Finset (ZMod p)} {d : ℕ} (hd : 2 ≤ d)
    {x y : ZMod p} (ne : x ≠ y)
    (e : bin S d (by omega) x = bin S d (by omega) y) :
    (turn (x-y) (sub_ne_zero.mpr ne)).Small S (1/d) := by
  intro z hz
  have step := FiniteSimultaneousApproximation.same_bin_difference p d
    (x*z).val (y*z).val (Fact.out : p.Prime).pos (congrArg Fin.val (congrFun e ⟨z,hz⟩))
  let i := ((x*z).val:ℤ)-(y*z).val
  change (d:ℤ)*|i| < p at step
  have norm : ((x-y)*z).valMinAbs=i := by
    apply (ZMod.valMinAbs_spec _ _).mpr
    refine ⟨by unfold i; push_cast; simp [sub_mul],?_⟩
    have bound : 2*|i| < (p:ℤ) := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hd : (2:ℤ) ≤ d) (abs_nonneg _)) step
    rw [Set.mem_Ioc]
    constructor <;> linarith [le_abs_self i,neg_le_abs i]
  change |((((x-y)*z).valMinAbs:ℤ):ℝ)/(p:ℝ)| ≤ 1/(d:ℝ)
  have ep : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have ed : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [norm,abs_div,abs_of_pos ep,div_le_div_iff₀ ep ed,one_mul,mul_comm]
  exact le_of_lt (by exact_mod_cast step : (d:ℝ)*|(i:ℝ)| < (p:ℝ))

end Field
#print axioms Field.same

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Integer words with an l1 height bound, indexed by their allowed marks. -/
def Word (S : Finset G) (h : ℕ) (z : G) :=
  ∃ w : S → ℤ, (∑ i, (w i).natAbs) ≤ h ∧ (∑ i : S, w i • i.val) = z

namespace Turn
variable (t : Turn G)
theorem norm_nsmul (std : t.Bounded) (z : G) (n : ℕ) :
    |t.f (n • z)| ≤ (n:ℝ) * |t.f z| := by
  induction n with
  | zero => simp [t.zero]
  | succ n ih =>
    rw [succ_nsmul,Nat.cast_succ, add_mul,one_mul]
    exact (t.tri std _ _).trans (add_le_add ih le_rfl)

theorem norm_zsmul (std : t.Bounded) (z : G) (n : ℤ) :
    |t.f (n • z)| ≤ (n.natAbs:ℝ) * |t.f z| := by
  rcases n with m|m
  · simpa using t.norm_nsmul std z m
  · have h : Int.negSucc m = -((m+1:ℕ):ℤ) := by omega
    rw [h,neg_smul,natCast_zsmul,Int.natAbs_neg,Int.natAbs_natCast]
    exact (t.neg_le std _).trans (t.norm_nsmul std z (m+1))

theorem word {S : Finset G} {d h : ℕ} {z : G} (std : t.Bounded) (hp : 0 < h)
    (dp : 0 < d) (small : t.Small S (1/(h*d:ℕ))) (e : Word S h z) :
    |t.f z| ≤ 1/(d:ℝ) := by
  obtain ⟨w,cap,rfl⟩ := e
  apply le_trans (t.triangle_sum std _ _)
  refine (sum_le_sum (g:=fun i => ((w i).natAbs:ℝ)*(1/(h*d:ℕ)))
    (fun i _ => (t.norm_zsmul std _ (w i)).trans
      (mul_le_mul_of_nonneg_left (small i i.property) (by positivity)))).trans ?_
  rw [← sum_mul,← Nat.cast_sum]
  refine (mul_le_mul_of_nonneg_right (show ((∑ i, (w i).natAbs:ℕ):ℝ) ≤ h from
    by exact_mod_cast cap) (show (0:ℝ) ≤ 1/(h*d:ℕ) from by positivity)).trans ?_
  push_cast
  exact le_of_eq (by field_simp)
end Turn

def Errors (F S₀ S₁ : Finset G) (h₀ h₁ : ℕ) : Prop :=
  ∀ f ∈ F, ∃ x y, Word S₀ h₀ x ∧ Word S₁ h₁ y ∧ f=x+y

namespace Field
variable {p : ℕ} [Fact p.Prime]

theorem boxes (S T U V : Finset (ZMod p)) {a b c d : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (less : a^S.card*b^T.card*c^U.card*d^V.card < p) :
    ∃ t : Turn (ZMod p), t.Bounded ∧ t.Small S (1/a) ∧ t.Small T (1/b) ∧
         t.Small U (1/c) ∧ t.Small V (1/d) := by
  classical
  let box := fun x : ZMod p => (bin S a (by omega) x,bin T b (by omega) x,
    bin U c (by omega) x,bin V d (by omega) x)
  obtain ⟨x,y,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt box
    (by simpa [Fintype.card_fun,ZMod.card,mul_assoc] using less)
  simp only [box,Prod.mk.injEq] at e
  exact ⟨_,bounded _ (sub_ne_zero.mpr ne),same ha ne e.1,same hb ne e.2.1,
    same hc ne e.2.2.1,same hd ne e.2.2.2⟩

theorem price (S T U V : Finset (ZMod p)) {a b c d : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (less : S.card*Real.log a+T.card*Real.log b+U.card*Real.log c+V.card*Real.log d <
      Real.log p) :
    ∃ t : Turn (ZMod p), t.Bounded ∧ t.Small S (1/a) ∧ t.Small T (1/b) ∧
         t.Small U (1/c) ∧ t.Small V (1/d) := by
  apply boxes S T U V ha hb hc hd
  by_contra! rev
  have ep : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h := Real.log_le_log ep (show (p:ℝ) ≤ ((a^S.card*b^T.card*c^U.card*d^V.card:ℕ):ℝ)
    from by exact_mod_cast rev)
  push_cast at h
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at h
  simp only [Real.log_pow] at h
  exact less.not_ge h
end Field

#print axioms Turn.word
#print axioms Field.price

namespace Field
variable {p : ℕ} [Fact p.Prime]

def Rsize (c k r : ℕ) := 12*c*((Raw.degree k r)^4+1)+1

noncomputable def budget (n c s₀ s₁ h₀ h₁ q m h d : ℕ) : ℝ :=
  s₀*Real.log (h₀*d:ℕ)+s₁*Real.log (h₁*d:ℕ)+
  (9*(c:ℝ)/q + h*(5*(m:ℝ))+8)*Real.log d + 4*Real.sqrt n * Real.log 128

/-- The exact, finite, uniform three-list test after the alphabet reduction. -/
theorem tests {C F S₀ S₁ S H M : Finset (ZMod p)} {n h₀ h₁ q m h d k : ℕ}
    (errors : Errors F S₀ S₁ h₀ h₁) (p₀ : 0 < h₀) (p₁ : 0 < h₁)
    (qp : 0 < q) (dp : 2 ≤ d)
    (cost : q*S.card ≤ 9*C.card) (hh : H.card^2 ≤ 16*n)
    (hm : M.card ≤ h*(5*m)+8)
    (less : budget n C.card S₀.card S₁.card h₀ h₁ q m h d < Real.log p) :
    let τ := Raw.height k * (2/(d:ℝ))
    ∃ t : Turn (ZMod p), t.Bounded ∧
      t.Small (scaled (F ∪ S) (Raw.height k)) τ ∧ t.Small H (1/128) ∧ t.Small M τ := by
  have bound : ((S ∪ M).card:ℝ) ≤ 9*(C.card:ℝ)/q + h*(5*(m:ℝ))+8 := by
    have qpos : (0:ℝ)<q := by exact_mod_cast qp
    have a : (S.card:ℝ) ≤ 9*(C.card:ℝ)/q :=
      (le_div_iff₀ qpos).mpr (by rw [mul_comm]; exact_mod_cast cost)
    have b : (M.card:ℝ) ≤ h*(5*(m:ℝ))+8 := by exact_mod_cast hm
    have c : ((S ∪ M).card:ℝ) ≤ (S.card:ℝ)+M.card := by exact_mod_cast card_union_le S M
    linarith
  have dh : (H.card:ℝ) ≤ 4*Real.sqrt n := by
    have b : (H.card:ℝ)^2 ≤ 16*n := by exact_mod_cast hh
    have s := Real.sqrt_le_sqrt b
    rw [Real.sqrt_sq (Nat.cast_nonneg _),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 16),
      show Real.sqrt 16 = 4 by norm_num] at s
    exact s
  have dd : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have dd' : 0 < (d:ℝ) := by linarith
  have y : 0 < (2:ℝ)/d := by positivity
  have z : 1/(d:ℝ) ≤ 2/d := by gcongr; norm_num
  obtain ⟨t,std,t₀,t₁,u,v⟩ := price S₀ S₁ (S ∪ M) H
    (show 2 ≤ h₀*d by nlinarith) (show 2 ≤ h₁*d by nlinarith) dp (show 2 ≤ 128 by norm_num)
    (lt_of_le_of_lt (add_le_add
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right bound (Real.log_nonneg dd)))
      (mul_le_mul_of_nonneg_right dh (Real.log_nonneg (by norm_num)))) less)
  have fine : t.Small (F ∪ S) (2/(d:ℝ)) := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨a,b,a0,b0,rfl⟩ := errors _ hx
      have smalla := t.word std p₀ (by omega : 0 < d) t₀ a0
      have smallb := t.word std p₁ (by omega : 0 < d) t₁ b0
      apply (t.tri std _ _).trans
      exact (add_le_add smalla smallb).trans_eq (by ring)
    exact (u _ (mem_union_left _ hx)).trans z
  refine ⟨t,std,fun x hx => in_scaled.mp hx t std _ y.le fine,by norm_num at v; exact v,?_⟩
  intro x hx
  have ph : 1 ≤ Raw.height k := by
    unfold Raw.height
    exact le_add_of_le_of_nonneg (by norm_num) (by positivity)
  exact ((u _ (mem_union_right _ hx)).trans z).trans (le_mul_of_one_le_left y.le ph)

theorem alphabet_finite {A C F S₀ S₁ : Finset (ZMod p)}
    (nus : NoUniqueSums A) (rep : ∀ x ∈ A, ∃ u ∈ C, ∃ v ∈ C, x-(u+v) ∈ F)
    {h₀ h₁ k q r h m d : ℕ}
    (errors : Errors F S₀ S₁ h₀ h₁) (p₀ : 0 < h₀) (p₁ : 0 < h₁)
    (kq : q ≤ k) (pos : 0 < q) (rp : 1 ≤ r)
    (room : (Petal.complexity C.card:ℝ)*q < Real.exp ((r:ℝ)/(q:ℝ)^8))
    (dp : 2 ≤ d) (cap : Rsize C.card k r + 1 ≤ m^2)
    (shrink : Rsize C.card k r * 23^h < 8*24^h)
    (rad : 103*(Raw.height k * (2/(d:ℝ)))*8^h < 1/32) :
    Real.log p ≤ budget A.card C.card S₀.card S₁.card h₀ h₁ q m h d := by
  by_contra! bad
  let τ := Raw.height k * (2/(d:ℝ))
  have ht : 0 ≤ τ := by unfold τ Raw.height; positivity
  have he : τ ≤ 1/128 := by
    have e : (1:ℝ) ≤ 8^h := one_le_pow₀ (by norm_num)
    change 103*τ*8^h < _ at rad
    nlinarith
  obtain ⟨S,cost,out⟩ := two_summand_reduce A C F nus rep kq pos rp room ht he (by norm_num)
  have test := fun (H M : Finset (ZMod p)) (hh : H.card^2 ≤ 16*A.card) (hm : M.card ≤ h*(5*m)+8) =>
    tests (k:=k) errors p₀ p₁ pos dp cost hh hm bad
  rcases out with none|⟨H,R,hh,hr,cov⟩
  · obtain ⟨t,_,sm,_,_⟩ := test ∅ ∅ (by simp) (by simp)
    exact none ⟨t,sm⟩
  have mp : 0 < m := by
    by_contra! h0
    rw [show m=0 by omega] at cap
    simp at cap
  exact tail_finish nus ht (by norm_num) cov h m mp ((Nat.add_le_add_right hr _).trans cap)
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ hr) shrink) rad (fun M => test H M hh)

end Field
#print axioms Field.alphabet_finite

end Green27.Sparse

end

/- 18. Green27.SparseEstimates -/
section

namespace Green27.Sparse
noncomputable section
namespace Field
variable {n : ℕ}

/-- The two height budgets in (2.2), with a common uniform constant K.
The second logarithmic height is at most K * log n. -/
structure Allowance (n s₀ s₁ h₀ h₁ : ℕ) (K : ℝ) : Prop where
  one : 1 ≤ K
  pos₀ : 0 < h₀
  pos₁ : 0 < h₁
  marks₀ : (s₀:ℝ) ≤ K*(n:ℝ)^(1/2-alpha+beta)
  marks₁ : (s₁:ℝ) ≤ K*(n:ℝ)^(1/2-xi)
  log₀ : Real.log h₀ ≤ K*(n:ℝ)^beta
  log₁ : Real.log h₁ ≤ K*Real.log n

def Q (n : ℕ) := up n 0.0003
def P (n : ℕ) := up n 0.003
def M (n : ℕ) := up n 0.35
def alphabetExp : ℝ := 0.5001

theorem qbound (s : Scale n) :
    0 < Q n ∧ (n:ℝ)^(0.0003:ℝ) ≤ Q n ∧ Cost n (Q n) 0.00031 := by
  obtain ⟨a,b,c⟩ := s.round (a:=0.0003) (by norm_num)
  exact ⟨a,b,c.up s (by norm_num [gap])⟩

theorem pbound (s : Scale n) :
    0 < P n ∧ (n:ℝ)^(0.003:ℝ) ≤ P n ∧ Cost n (P n) 0.00301 := by
  obtain ⟨a,b,c⟩ := s.round (a:=0.003) (by norm_num)
  exact ⟨a,b,c.up s (by norm_num [gap])⟩

theorem mbound (s : Scale n) :
    0 < M n ∧ (n:ℝ)^(0.35:ℝ) ≤ M n ∧ Cost n (M n) 0.36 := by
  obtain ⟨a,b,c⟩ := s.round (a:=0.35) (by norm_num)
  exact ⟨a,b,c.up s (by norm_num [gap])⟩

theorem raw_cost (s : Scale n) :
    Cost n (Raw.height (Q n)) 0.001 ∧
    Cost n (Raw.degree (Q n) (P n)) 0.023 := by
  have q := (qbound s).2.2
  have r := (pbound s).2.2
  have one := s.const (by norm_num : (0:ℝ) ≤ 1) (by norm_num)
  have two := s.const (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have eight := s.const (by norm_num : (0:ℝ) ≤ 8) (by norm_num)
  have large := s.const (by norm_num : (0:ℝ) ≤ 4*10^8) (by norm_num)
  have a := (two.prod q s).sum one s (d:=0.00032) (by norm_num [gap]) (by norm_num [gap])
  constructor
  · exact large.sum (eight.prod (a.prod large s) s) s (by norm_num [gap]) (by norm_num [gap])
  have c₁ := s.const (by norm_num : (0:ℝ) ≤ 64) (by norm_num)
  have c₂ := s.const (by norm_num : (0:ℝ) ≤ 256) (by norm_num)
  have d := c₂.prod (eight.prod (eight.prod ((c₁.prod r s).times 7 s) s) s) s
  have e := one.sum (eight.prod d s) s (d:=0.022) (by norm_num [gap]) (by norm_num [gap])
  unfold Raw.degree Petal.dstep
  push_cast
  exact (q.prod e s).up s (b:=0.023) (by norm_num)

theorem size_cost {l : ℕ} (s : Scale n) (cl : Cost n l alphabetExp) :
    Cost n ((Rsize l (Q n) (P n):ℝ)+1) 0.60 := by
  have one := s.const (by norm_num : (0:ℝ) ≤ 1) (by norm_num)
  have a := s.const (by norm_num : (0:ℝ) ≤ 12) (by norm_num)
  have b := ((raw_cost s).2.times 4 s).sum one s (d:=0.093)
    (by norm_num [gap]) (by norm_num [gap])
  have c := (((a.prod cl s).prod b s).sum one s (d:=0.595)
    (by norm_num [alphabetExp,gap]) (by norm_num [gap]))
  unfold Rsize
  push_cast
  exact c.sum one s (by norm_num [gap]) (by norm_num [gap])

theorem cap_size {l : ℕ} (s : Scale n) (cl : Cost n l alphabetExp) :
    Rsize l (Q n) (P n)+1 ≤ (M n)^2 ∧
      Rsize l (Q n) (P n)*23^(rounds n) < 8*24^(rounds n) := by
  have real := size_cost s cl
  have a := real.up s (show (0.60:ℝ) ≤ 0.35*(2:ℕ) by norm_num)
  have e := a.2
  rw [Real.rpow_mul_natCast s.pos.le] at e
  have bound := e.trans (pow_le_pow_left₀ (Real.rpow_nonneg s.pos.le _) (mbound s).2.1 2)
  have b := (real.up s (show (0.60:ℝ) ≤ 1 by norm_num)).2
  rw [Real.rpow_one] at b
  have b' : Rsize l (Q n) (P n)+1 ≤ n := by exact_mod_cast b
  constructor
  · exact_mod_cast bound
  have lt := Nat.mul_le_mul_right (23^(rounds n))
    (show Rsize l (Q n) (P n) ≤ n by omega)
  exact lt_of_le_of_lt lt ((round_drop s).trans_le (Nat.le_mul_of_pos_left _ (by norm_num)))

theorem sample_room {l : ℕ} (s : Scale n) (cl : Cost n l alphabetExp) :
    (Petal.complexity l:ℝ) * Q n < Real.exp ((P n:ℝ)/(Q n:ℝ)^8) := by
  have cp := s.const (by norm_num : (0:ℝ) ≤ 256) (by norm_num)
  have upper : (Petal.complexity l:ℝ) * Q n ≤ (n:ℝ)^6 := by
    have c := ((cp.prod (cp.prod (cl.times 8 s) s) s).prod (qbound s).2.2 s).up s
      (b:=6) (by norm_num [gap,alphabetExp])
    unfold Petal.complexity
    push_cast
    simpa using c.2
  have np := s.pos
  apply lt_of_le_of_lt upper
  apply (Real.log_lt_iff_lt_exp (by positivity : (0:ℝ) < (n:ℝ)^6)).mp
  have qp := (qbound s).1
  apply (lt_div_iff₀ (by positivity : (0:ℝ) < (Q n:ℝ)^8)).mpr
  rw [Real.log_pow]
  have six := s.const (by norm_num : (0:ℝ) ≤ (6:ℕ)) (by norm_num)
  have u := (six.prod s.log_cost s).prod ((qbound s).2.2.times 8 s) s
  exact lt_of_le_of_lt u.2 (lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt s.lt
    (by norm_num [gap])) (pbound s).2.1)

def bins (n : ℕ) := (10000*n)*8^(rounds n)

theorem bins_pos (s : Scale n) : 2 ≤ bins n :=
  le_trans (show 2 ≤ 10000*n by have := s.big; omega)
    (Nat.le_mul_of_pos_right _ (by positivity))

theorem rad_bound (s : Scale n) :
    103*(Raw.height (Q n) * (2/(bins n:ℝ)))*8^(rounds n) < (1:ℝ)/32 := by
  have np := s.pos
  have le := ((raw_cost s).1.up s (show (0.001:ℝ) ≤ 1 by norm_num)).2
  rw [Real.rpow_one] at le
  have hl : 32 * 103 * Raw.height (Q n) * 2 < 10000*(n:ℝ) := by linarith
  unfold bins
  push_cast
  have hb : (0:ℝ)<8^(rounds n) := by positivity
  field_simp
  linarith

theorem log_d_cost (s : Scale n) :
    Cost n (Real.log (bins n:ℝ)) (7*gap) := by
  have np := s.pos
  unfold bins
  push_cast
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow]
  have cb : Cost n (Real.log 10000) gap :=
    s.const (Real.log_nonneg (by norm_num))
      ((Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10000)).trans (by norm_num))
  have ce : Cost n (Real.log 8) gap :=
    s.const (Real.log_nonneg (by norm_num))
      ((Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)).trans (by norm_num))
  have top := cb.sum s.log_cost s (d:=3*gap) (by norm_num [gap]) (by norm_num [gap])
  exact top.sum ((rounds_cost s).prod ce s) s (by norm_num [gap]) (by norm_num [gap])

theorem gain {s₀ s₁ h₀ h₁ l : ℕ} {K : ℝ}
    (s : Scale n) (hk : K ≤ (n:ℝ)^gap)
    (b : Allowance n s₀ s₁ h₀ h₁ K)
    (cl : Cost n l alphabetExp) :
    budget n l s₀ s₁ h₀ h₁ (Q n) (M n) (rounds n) (bins n) ≤
      (3+4*Real.log 128)*Real.sqrt n := by
  have kc : Cost n K gap := ⟨by linarith [b.one],hk⟩
  have ld := log_d_cost s
  have a₀ : Cost n s₀ (gap+(1/2-alpha+beta)) :=
    ⟨Nat.cast_nonneg _,b.marks₀.trans (kc.prod (s.npow _) s).2⟩
  have a₁ : Cost n s₁ (gap+(1/2-xi)) :=
    ⟨Nat.cast_nonneg _,b.marks₁.trans (kc.prod (s.npow _) s).2⟩
  have g₀ : Cost n (Real.log h₀) (gap+beta) :=
    ⟨Real.log_nonneg (by exact_mod_cast (show 1 ≤ h₀ from b.pos₀)),b.log₀.trans (kc.prod (s.npow _) s).2⟩
  have g₁ : Cost n (Real.log h₁) (3*gap) := by
    refine ⟨Real.log_nonneg (by exact_mod_cast (show 1 ≤ h₁ from b.pos₁)),?_⟩
    exact b.log₁.trans ((kc.prod s.log_cost s).up s (by norm_num [gap])).2
  have p₀ := a₀.prod (g₀.sum ld s (d:=beta+2*gap) (by norm_num [beta,gap])
    (by norm_num [beta,gap])) s
  have p₁ := a₁.prod (g₁.sum ld s (d:=8*gap) (by norm_num [gap]) (by norm_num [gap])) s
  have C₉ := s.const (by norm_num : (0:ℝ) ≤ 9) (by norm_num)
  have C₅ := s.const (by norm_num : (0:ℝ) ≤ 5) (by norm_num)
  have C₈ := s.const (by norm_num : (0:ℝ) ≤ 8) (by norm_num)
  have x := (C₉.prod cl s).over s (qbound s).2.1
  have y := (rounds_cost s).prod (C₅.prod (mbound s).2.2 s) s
  have z := (x.sum y s (d:=0.4999) (by norm_num [gap,alphabetExp]) (by norm_num [gap])).sum
    C₈ s (d:=0.49991) (by norm_num [gap]) (by norm_num [gap])
  have p₂ := z.prod ld s
  have sqrt {v e : ℝ} (h : Cost n v e) (le : e ≤ 1/2) : v ≤ Real.sqrt n := by
    rw [Real.sqrt_eq_rpow]; exact (h.up s le).2
  have c₀ := sqrt p₀ (by norm_num [gap,beta,alpha])
  have c₁ := sqrt p₁ (by norm_num [gap,xi])
  have c₂ := sqrt p₂ (by norm_num [gap])
  have p0 := b.pos₀
  have p1 := b.pos₁
  have dp : 0 < bins n := lt_of_lt_of_le (by decide) (bins_pos s)
  unfold budget
  rw [Nat.cast_mul h₀, Nat.cast_mul h₁, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  linarith only [c₀,c₁,c₂]

end Field
end
end Green27.Sparse

end

/- 19. Green27.Transfer -/
section

namespace Green27
variable {K : Type*} [Field K] [DecidableEq K]

def Balanced (C : Finset K) : Prop :=
  C.Nonempty ∧ ∀ x ∈ C, ∃ u ∈ C, ∃ v ∈ C,
    u + v = x + x ∧ u ≠ v ∧ u ≠ x ∧ v ≠ x

def WeakTernaryBalanced (C : Finset K) : Prop :=
  C.Nonempty ∧ ∀ x ∈ C, ∃ u ∈ C, ∃ v ∈ C, ∃ w ∈ C,
    u + v + w = x + x + x ∧ ¬ (u = x ∧ v = x ∧ w = x)

theorem samePair_sum {a b c d : K} (h : SamePair a b c d) : a + b = c + d := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring

/-- The two recombinations can both fail only in the triple-coincidence case. -/
theorem recombination_exception {C : Finset K} {a b c d : K}
    (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hd : d ∈ C)
    (h₁ : SamePair (a+b) (c+d) (a+c) (b+d))
    (h₂ : SamePair (a+b) (c+d) (a+d) (b+c)) :
    ∃ x ∈ C, ∃ y ∈ C, SamePair (a+b) (c+d) (x+x) (x+y) := by
  rcases h₁ with ⟨h₁, _⟩ | ⟨h₁, _⟩ <;>
    rcases h₂ with ⟨h₂, _⟩ | ⟨h₂, _⟩
  · have hbc : b = c := by linear_combination h₁
    have hbd : b = d := by linear_combination h₂
    subst c; subst d
    exact ⟨b, hb, a, ha, Or.inr ⟨add_comm _ _, rfl⟩⟩
  · have hbc : b = c := by linear_combination h₁
    have had : a = c := by linear_combination h₂
    subst c; subst b
    exact ⟨a, ha, d, hd, Or.inl ⟨rfl, rfl⟩⟩
  · have had : a = d := by linear_combination h₁
    have hbd : b = d := by linear_combination h₂
    subst d; subst b
    exact ⟨a, ha, c, hc, Or.inl ⟨rfl, add_comm _ _⟩⟩
  · have had : a = d := by linear_combination h₁
    have hac : a = c := by linear_combination h₂
    subst d; subst c
    exact ⟨a, ha, b, hb, Or.inr ⟨rfl, rfl⟩⟩

theorem sumset_nus_of_exceptional_repairs {C : Finset K} (hne : C.Nonempty)
    (hex : ∀ x ∈ C, ∀ y ∈ C, ∃ u ∈ Sumset C, ∃ v ∈ Sumset C,
      (x+x)+(x+y)=u+v ∧ ¬ SamePair (x+x) (x+y) u v) :
    NoUniqueSums (Sumset C) := by
  have hR : Repairs (Sumset C) := by
    intro s hs t ht
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sumset.mp hs
    obtain ⟨c, hc, d, hd, rfl⟩ := mem_sumset.mp ht
    by_cases h₁ : SamePair (a+b) (c+d) (a+c) (b+d)
    · by_cases h₂ : SamePair (a+b) (c+d) (a+d) (b+c)
      · obtain ⟨x, hx, y, hy, hp⟩ := recombination_exception ha hb hc hd h₁ h₂
        obtain ⟨u, hu, v, hv, heq, hdiff⟩ := hex x hx y hy
        refine ⟨u, hu, v, hv, (samePair_sum hp).trans heq, ?_⟩
        exact fun h => hdiff (samePair_trans (samePair_symm hp) h)
      · exact ⟨a+d, add_mem_sumset ha hd, b+c, add_mem_sumset hb hc,
          by ring, h₂⟩
    · exact ⟨a+c, add_mem_sumset ha hc, b+d, add_mem_sumset hb hd,
        by ring, h₁⟩
  exact ⟨repairs_card_two (sumset_nonempty hne) hR, hR⟩

/-- Appendix A: balanced seeds have NUS sumsets. -/
theorem balanced_sumset_nus {C : Finset K} (hC : Balanced C) :
    NoUniqueSums (Sumset C) := by
  apply sumset_nus_of_exceptional_repairs hC.1
  intro x hx y hy
  obtain ⟨u, hu, v, hv, huv, hne, hux, hvx⟩ := hC.2 x hx
  by_cases huy : u+y = x+x
  · have hvy : v+y ≠ x+x := by
      intro h
      exact hne (add_right_cancel (huy.trans h.symm))
    have hvy' : v+y ≠ x+y := fun h => hvx (add_right_cancel h)
    refine ⟨v+y, add_mem_sumset hv hy, u+x, add_mem_sumset hu hx,
      by linear_combination -huv, ?_⟩
    rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact hvy h.symm
    · exact hvy' h.symm
  · have huy' : u+y ≠ x+y := fun h => hux (add_right_cancel h)
    refine ⟨u+y, add_mem_sumset hu hy, v+x, add_mem_sumset hv hx,
      by linear_combination -huv, ?_⟩
    rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact huy h.symm
    · exact huy' h.symm

theorem nus_balanced (htwo : (2 : K) ≠ 0) {C : Finset K} (hC : NoUniqueSums C) :
    Balanced C := by
  refine ⟨nus_nonempty hC, ?_⟩
  intro x hx
  obtain ⟨u, hu, v, hv, hsum, hdiff⟩ := hC.2 x hx x hx
  have hux : u ≠ x := by
    intro h
    have hvx : v = x := by linear_combination -hsum - h
    exact hdiff (Or.inl ⟨h.symm, hvx.symm⟩)
  have hvx : v ≠ x := by
    intro h
    apply hux
    linear_combination -hsum - h
  have huv : u ≠ v := by
    intro h
    have hmul : (2 : K) * (u-x) = 0 := by linear_combination -hsum + h
    have hueq : u = x := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left htwo)
    exact hux hueq
  exact ⟨u, hu, v, hv, hsum.symm, huv, hux, hvx⟩

theorem ternary_good_entry (htwo : (2 : K) ≠ 0) (hthree : (3 : K) ≠ 0)
    {x y u v w : K} (hsum : u+v+w=x+x+x)
    (hne : ¬ (u=x ∧ v=x ∧ w=x)) :
    ∃ z, (z=u ∨ z=v ∨ z=w) ∧ z ≠ x ∧ z ≠ x+x-y := by
  by_contra! h
  have hu : u=x ∨ u=x+x-y := by
    by_cases hux : u=x
    · exact Or.inl hux
    · exact Or.inr (h u (Or.inl rfl) hux)
  have hv : v=x ∨ v=x+x-y := by
    by_cases hvx : v=x
    · exact Or.inl hvx
    · exact Or.inr (h v (Or.inr (Or.inl rfl)) hvx)
  have hw : w=x ∨ w=x+x-y := by
    by_cases hwx : w=x
    · exact Or.inl hwx
    · exact Or.inr (h w (Or.inr (Or.inr rfl)) hwx)
  rcases hu with hu | hu <;> rcases hv with hv | hv <;> rcases hw with hw | hw
  · exact hne ⟨hu, hv, hw⟩
  all_goals
    rw [hu, hv, hw] at hsum
    have hxy : x=y := by
      first
      | apply sub_eq_zero.mp; linear_combination hsum
      | have hz : (2 : K) * (x-y) = 0 := by linear_combination hsum
        exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left htwo)
      | have hz : (3 : K) * (x-y) = 0 := by linear_combination hsum
        exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hthree)
    apply hne
    simp_all

/-- Appendix A: the weak ternary transfer, in any field of characteristic not 2 or 3. -/
theorem weak_ternary_sumset_nus (htwo : (2 : K) ≠ 0) (hthree : (3 : K) ≠ 0)
    {C : Finset K} (hC : WeakTernaryBalanced C) : NoUniqueSums (Sumset C) := by
  apply sumset_nus_of_exceptional_repairs hC.1
  intro x hx y hy
  obtain ⟨u, hu, v, hv, w, hw, hsum, hne⟩ := hC.2 x hx
  obtain ⟨z, hz, hzx, hzy⟩ := ternary_good_entry htwo hthree hsum hne (y := y)
  have hzsum₁ : z+y ≠ x+x := by
    intro h
    apply hzy
    linear_combination h
  have hzsum₂ : z+y ≠ x+y := fun h => hzx (add_right_cancel h)
  have hdiff : ∀ q, ¬ SamePair (x+x) (x+y) (z+y) q := by
    intro q
    rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact hzsum₁ h.symm
    · exact hzsum₂ h.symm
  rcases hz with rfl | rfl | rfl
  · exact ⟨z+y, add_mem_sumset hu hy, v+w, add_mem_sumset hv hw,
      by linear_combination -hsum, hdiff _⟩
  · exact ⟨z+y, add_mem_sumset hv hy, u+w, add_mem_sumset hu hw,
      by linear_combination -hsum, hdiff _⟩
  · exact ⟨z+y, add_mem_sumset hw hy, u+v, add_mem_sumset hu hv,
      by linear_combination -hsum, hdiff _⟩

theorem weak_ternary_sumset_nus_zmod {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    {C : Finset (ZMod p)} (hC : WeakTernaryBalanced C) : NoUniqueSums (Sumset C) := by
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    have := Nat.le_of_dvd (by norm_num : 0 < 2) hd
    omega
  have hthree : (3 : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 3 p).mp hz
    have := Nat.le_of_dvd (by norm_num : 0 < 3) hd
    omega
  exact weak_ternary_sumset_nus htwo hthree hC

end Green27

#print axioms Green27.balanced_sumset_nus
#print axioms Green27.nus_balanced
#print axioms Green27.weak_ternary_sumset_nus
#print axioms Green27.weak_ternary_sumset_nus_zmod

end

/- 20. Green27.BinaryArithmetic -/
section

namespace Green27
noncomputable section

def binaryPrefix (p j : ℕ) : ℕ := p/2^j

theorem binaryPrefix_zero (p : ℕ) : binaryPrefix p 0=p := by simp [binaryPrefix]

theorem binaryPrefix_step (p j : ℕ) :
    binaryPrefix p j=2*binaryPrefix p (j+1)+binaryPrefix p j%2 := by
  have h := Nat.mod_add_div (binaryPrefix p j) 2
  have heq : binaryPrefix p (j+1)=binaryPrefix p j/2 := by
    simp only [binaryPrefix,pow_succ,Nat.div_div_eq_div_mul]
  rw [heq]
  omega

theorem binaryPrefix_pos {p j : ℕ} (hp : 0 < p) (hj : j ≤ Nat.log 2 p) : 0 < binaryPrefix p j := by
  apply Nat.div_pos
  · exact (Nat.pow_le_pow_right (by norm_num) hj).trans (Nat.pow_log_le_self 2 (by omega))
  · positivity

theorem binaryPrefix_antitone (p : ℕ) : Antitone (binaryPrefix p) := by
  intro j k hjk
  exact Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) hjk) (by positivity)

theorem binaryPrefix_strict {p j k : ℕ} (hp : 0 < p) (hjk : j < k) (hk : k ≤ Nat.log 2 p) :
    binaryPrefix p k < binaryPrefix p j := by
  have hpos := binaryPrefix_pos hp (show j+1 ≤ Nat.log 2 p by omega)
  have hstep := binaryPrefix_step p j
  have hmono := binaryPrefix_antitone p (show j+1 ≤ k by omega)
  omega

theorem binaryPrefix_last {p : ℕ} (hp : 0 < p) : binaryPrefix p (Nat.log 2 p)=1 := by
  have hlo := Nat.pow_log_le_self 2 (by omega : p ≠ 0)
  have hhi := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
  have hpow : 0 < (2 : ℕ)^(Nat.log 2 p) := by positivity
  have hpos := binaryPrefix_pos hp (le_refl (Nat.log 2 p))
  have hdiv : p/(2^Nat.log 2 p) < 2 := by
    apply (Nat.div_lt_iff_lt_mul hpow).mpr
    simpa only [pow_succ,mul_comm] using hhi
  change p/2^Nat.log 2 p=1
  change 0 < p/2^Nat.log 2 p at hpos
  omega

theorem binaryPrefix_le_half {p j : ℕ} (hj : 1 ≤ j) : binaryPrefix p j ≤ p/2 := by
  simpa [binaryPrefix] using binaryPrefix_antitone p hj

theorem binary_log_pos {p : ℕ} (hp : 2 ≤ p) : 1 ≤ Nat.log 2 p := by
  apply Nat.le_log_of_pow_le (by norm_num)
  simpa using hp

end
end Green27

end

/- 21. Green27.BinarySeed -/
section

namespace Green27
noncomputable section

def binaryPositive (p : ℕ) : Finset (ZMod p) :=
  (Finset.Icc 1 (Nat.log 2 p)).image (fun j => (binaryPrefix p j : ZMod p))

def binarySeed (p : ℕ) : Finset (ZMod p) := insert 0 (binaryPositive p ∪ (binaryPositive p).image Neg.neg)

theorem binarySeed_zero_mem (p : ℕ) : (0 : ZMod p) ∈ binarySeed p := Finset.mem_insert_self _ _

theorem binaryPositive_subset_seed (p : ℕ) : binaryPositive p ⊆ binarySeed p :=
  Finset.subset_union_left.trans (Finset.subset_insert _ _)

theorem binarySeed_neg_mem {p : ℕ} {x : ZMod p} (hx : x ∈ binarySeed p) : -x ∈ binarySeed p := by
  rcases Finset.mem_insert.mp hx with rfl | hx
  · simpa using binarySeed_zero_mem p
  rcases Finset.mem_union.mp hx with hx | hx
  · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩))
  · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    simpa using binaryPositive_subset_seed p hy

theorem binarySeed_one_mem {p : ℕ} (hp : 2 ≤ p) : (1 : ZMod p) ∈ binarySeed p := by
  apply binaryPositive_subset_seed p
  apply Finset.mem_image.mpr
  refine ⟨Nat.log 2 p,Finset.mem_Icc.mpr ⟨binary_log_pos hp,le_refl _⟩,?_⟩
  rw [binaryPrefix_last (by omega),Nat.cast_one]

theorem binaryPrefix_mod_ne_zero {p j : ℕ} (hp : 2 ≤ p) (hj : 1 ≤ j ∧ j ≤ Nat.log 2 p) :
    (binaryPrefix p j : ZMod p) ≠ 0 := by
  have hpos := binaryPrefix_pos (by omega : 0 < p) hj.2
  have hhalf := binaryPrefix_le_half hj.1 (p := p)
  have hlt : binaryPrefix p j < p := by omega
  intro hz
  have h := (ZMod.natCast_eq_zero_iff _ p).mp hz
  exact (Nat.not_dvd_of_pos_of_lt hpos hlt) h

theorem binaryPrefix_mod_injective {p : ℕ} (hp : 2 ≤ p) :
    Set.InjOn (fun j => (binaryPrefix p j : ZMod p)) (Set.Icc 1 (Nat.log 2 p)) := by
  intro j hj k hk heq
  have hjlt : binaryPrefix p j < p := by have := binaryPrefix_le_half hj.1 (p := p); omega
  have hklt : binaryPrefix p k < p := by have := binaryPrefix_le_half hk.1 (p := p); omega
  have h := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt hjlt,ZMod.val_natCast_of_lt hklt] at h
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · have := binaryPrefix_strict (by omega : 0 < p) hjk hk.2
    omega
  · rfl
  · have := binaryPrefix_strict (by omega : 0 < p) hkj hj.2
    omega

theorem midpoint_nontrivial_of_first {K : Type*} [Field K] (htwo : (2 : K) ≠ 0)
    {x u v : K} (hs : u+v=x+x) (hu : u ≠ x) : u ≠ v ∧ v ≠ x := by
  have hv : v ≠ x := by intro h; apply hu; linear_combination hs-h
  refine ⟨?_,hv⟩
  intro huv
  have hh : (2 : K)*(u-x)=0 := by linear_combination hs+huv
  exact hu (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left htwo))

theorem binary_positive_midpoint {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {j : ℕ} (hj : 1 ≤ j ∧ j ≤ Nat.log 2 p) :
    ∃ u ∈ binarySeed p, ∃ v ∈ binarySeed p,
      u+v=(binaryPrefix p j : ZMod p)+(binaryPrefix p j : ZMod p) ∧ u ≠ (binaryPrefix p j : ZMod p) := by
  let k := j-1
  let q := binaryPrefix p k
  let r := q%2
  have hkj : k+1=j := by dsimp [k]; omega
  have hs := binaryPrefix_step p k
  rw [hkj] at hs
  have hqmem : (q : ZMod p) ∈ binarySeed p := by
    by_cases hk : k=0
    · have heq : q=p := by simp [q,hk,binaryPrefix_zero]
      simpa [heq] using binarySeed_zero_mem p
    · apply binaryPositive_subset_seed p
      exact Finset.mem_image.mpr ⟨k,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,rfl⟩
  have hrmem : -(r : ZMod p) ∈ binarySeed p := by
    have hr : r=0 ∨ r=1 := by dsimp [r]; omega
    rcases hr with hr | hr
    · rw [hr]
      simpa using binarySeed_zero_mem p
    · rw [hr]
      simpa using binarySeed_neg_mem (binarySeed_one_mem (by omega : 2 ≤ p))
  have hne : (q : ZMod p) ≠ (binaryPrefix p j : ZMod p) := by
    by_cases hk : k=0
    · have heq : q=p := by simp [q,hk,binaryPrefix_zero]
      simpa [heq,eq_comm] using binaryPrefix_mod_ne_zero (by omega : 2 ≤ p) hj
    · intro he
      have h := binaryPrefix_mod_injective (by omega : 2 ≤ p)
        (show k ∈ Set.Icc 1 (Nat.log 2 p) from ⟨by omega,by omega⟩) hj he
      omega
  refine ⟨(q : ZMod p),hqmem,-(r : ZMod p),hrmem,?_,hne⟩
  have hcast : (q : ZMod p)=2*(binaryPrefix p j : ZMod p)+(r : ZMod p) := by
    dsimp [q,r]
    have hh := congrArg (fun n : ℕ => (n : ZMod p)) hs
    push_cast at hh
    exact hh
  linear_combination hcast

end
end Green27

end

/- 22. Green27.BinaryBalance -/
section

namespace Green27
noncomputable section

theorem binarySeed_balanced {p : ℕ} [Fact p.Prime] (hp : 2 < p) : Balanced (binarySeed p) := by
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    have := Nat.le_of_dvd (by norm_num : 0 < 2) hd
    omega
  have hposcert (x : ZMod p) (hx : x ∈ binaryPositive p) :
      ∃ u ∈ binarySeed p, ∃ v ∈ binarySeed p, u+v=x+x ∧ u ≠ v ∧ u ≠ x ∧ v ≠ x := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u,hu,v,hv,hs,hu'⟩ := binary_positive_midpoint hp (Finset.mem_Icc.mp hj)
    have hn := midpoint_nontrivial_of_first htwo hs hu'
    exact ⟨u,hu,v,hv,hs,hn.1,hu',hn.2⟩
  refine ⟨⟨0,binarySeed_zero_mem p⟩,?_⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · have h1 := binarySeed_one_mem (by omega : 2 ≤ p)
    have hs : (1 : ZMod p)+(-1)=0+0 := by ring
    have hn := midpoint_nontrivial_of_first htwo hs (by exact one_ne_zero)
    exact ⟨1,h1,-1,binarySeed_neg_mem h1,hs,hn.1,one_ne_zero,hn.2⟩
  rcases Finset.mem_union.mp hx with hx | hx
  · exact hposcert x hx
  · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u,hu,v,hv,hs,huv,huy,hvy⟩ := hposcert y hy
    refine ⟨-u,binarySeed_neg_mem hu,-v,binarySeed_neg_mem hv,?_,?_,?_,?_⟩
    · linear_combination -hs
    · exact fun h => huv (neg_injective h)
    · exact fun h => huy (neg_injective h)
    · exact fun h => hvy (neg_injective h)

theorem binaryPositive_nonzero {p : ℕ} (hp : 2 ≤ p) {x : ZMod p} (hx : x ∈ binaryPositive p) : x ≠ 0 := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
  exact binaryPrefix_mod_ne_zero hp (Finset.mem_Icc.mp hj)

theorem binaryPositive_ne_neg {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {x y : ZMod p} (hx : x ∈ binaryPositive p) (hy : y ∈ binaryPositive p) : x ≠ -y := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hy
  have hj' := Finset.mem_Icc.mp hj
  have hk' := Finset.mem_Icc.mp hk
  have hjpos := binaryPrefix_pos (by omega : 0 < p) hj'.2
  have hkpos := binaryPrefix_pos (by omega : 0 < p) hk'.2
  have hjhalf := binaryPrefix_le_half hj'.1 (p := p)
  have hkhalf := binaryPrefix_le_half hk'.1 (p := p)
  have hmod : p%2=1 := (Fact.out : p.Prime).mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hpos : 0 < binaryPrefix p j+binaryPrefix p k := by omega
  have hlt : binaryPrefix p j+binaryPrefix p k < p := by omega
  intro h
  have hz : ((binaryPrefix p j+binaryPrefix p k : ℕ) : ZMod p)=0 := by push_cast; rw [h]; ring
  exact Nat.not_dvd_of_pos_of_lt hpos hlt ((ZMod.natCast_eq_zero_iff _ p).mp hz)

theorem binaryPositive_card {p : ℕ} (hp : 2 ≤ p) : (binaryPositive p).card=Nat.log 2 p := by
  unfold binaryPositive
  rw [Finset.card_image_of_injOn]
  · simp
  · intro j hj k hk heq
    exact binaryPrefix_mod_injective hp (Finset.mem_Icc.mp hj) (Finset.mem_Icc.mp hk) heq

theorem binarySeed_card {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    (binarySeed p).card=2*Nat.log 2 p+1 := by
  have h0 : (0 : ZMod p) ∉ binaryPositive p ∪ (binaryPositive p).image Neg.neg := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact binaryPositive_nonzero (by omega : 2 ≤ p) h rfl
    · obtain ⟨x,hx,hx0⟩ := Finset.mem_image.mp h
      exact binaryPositive_nonzero (by omega : 2 ≤ p) hx (neg_eq_zero.mp hx0)
  have hdis : Disjoint (binaryPositive p) ((binaryPositive p).image Neg.neg) := by
    apply Finset.disjoint_left.mpr
    intro x hx hneg
    obtain ⟨y,hy,heq⟩ := Finset.mem_image.mp hneg
    exact binaryPositive_ne_neg hp hx hy heq.symm
  unfold binarySeed
  rw [Finset.card_insert_of_notMem h0,Finset.card_union_of_disjoint hdis,
    Finset.card_image_of_injective _ neg_injective,binaryPositive_card (by omega : 2 ≤ p)]
  omega

end
end Green27

end

/- 23. Green27.SumsetCard -/
section

namespace Green27
noncomputable section

def symmetricPairSum {G : Type*} [AddCommGroup G] : Sym2 G → G :=
  Sym2.lift ⟨fun a b => a+b,add_comm⟩

theorem sumset_eq_symmetric_image {G : Type*} [AddCommGroup G] [DecidableEq G]
    (C : Finset G) : Sumset C=C.sym2.image symmetricPairSum := by
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sumset.mp hx
    exact Finset.mem_image.mpr ⟨s(a,b),Finset.mk_mem_sym2_iff.mpr ⟨ha,hb⟩,rfl⟩
  · intro hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
    induction q using Sym2.ind with
    | _ a b =>
      obtain ⟨ha,hb⟩ := Finset.mk_mem_sym2_iff.mp hq
      exact add_mem_sumset ha hb

theorem sumset_card_le_choose {G : Type*} [AddCommGroup G] [DecidableEq G]
    (C : Finset G) : (Sumset C).card ≤ Nat.choose (C.card+1) 2 := by
  rw [sumset_eq_symmetric_image]
  exact Finset.card_image_le.trans (Finset.card_sym2 C).le

theorem sumset_card_le_of_card_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (C : Finset G) {n : ℕ} (hn : C.card ≤ n) :
    (Sumset C).card ≤ Nat.choose (n+1) 2 :=
  (sumset_card_le_choose C).trans (Nat.choose_le_choose 2 (by omega))

end
end Green27

end

/- 24. Green27.ImageSaving -/
section

namespace Green27
noncomputable section

theorem image_card_saving {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S T : Finset α) (f : α → β) (c : β) (hsub : T ⊆ S)
    (hc : ∀ x ∈ T, f x=c) : (S.image f).card ≤ S.card-T.card+1 := by
  have himage : S.image f ⊆ insert c ((S \ T).image f) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    by_cases hT : x ∈ T
    · rw [hc x hT]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x,Finset.mem_sdiff.mpr ⟨hx,hT⟩,rfl⟩)
  have h₁ := Finset.card_le_card himage
  have h₂ := Finset.card_insert_le c ((S \ T).image f)
  have h₃ : ((S \ T).image f).card ≤ (S \ T).card := Finset.card_image_le
  rw [Finset.card_sdiff_of_subset hsub] at h₃
  omega

end
end Green27

end

/- 25. Green27.BinarySumset -/
section

namespace Green27
noncomputable section

def binaryZeroPairs (p : ℕ) : Finset (Sym2 (ZMod p)) :=
  insert s(0,0) ((binaryPositive p).image (fun x => s(x,-x)))

theorem binaryZeroPairs_card {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    (binaryZeroPairs p).card=Nat.log 2 p+1 := by
  have hnot : s((0 : ZMod p),0) ∉ (binaryPositive p).image (fun x => s(x,-x)) := by
    intro h
    obtain ⟨x,hx,heq⟩ := Finset.mem_image.mp h
    have hh := (Sym2.mk_eq_mk_iff (p := (x,-x)) (q := (0,0))).mp heq
    rcases hh with hh | hh
    · exact binaryPositive_nonzero (by omega : 2 ≤ p) hx (congrArg Prod.fst hh)
    · exact binaryPositive_nonzero (by omega : 2 ≤ p) hx (congrArg Prod.fst hh)
  have hinj : Set.InjOn (fun x : ZMod p => s(x,-x)) (binaryPositive p) := by
    intro x hx y hy heq
    rcases (Sym2.mk_eq_mk_iff (p := (x,-x)) (q := (y,-y))).mp heq with h | h
    · exact congrArg Prod.fst h
    · exact False.elim (binaryPositive_ne_neg hp hx hy (congrArg Prod.fst h))
  unfold binaryZeroPairs
  rw [Finset.card_insert_of_notMem hnot,Finset.card_image_of_injOn hinj,
    binaryPositive_card (by omega : 2 ≤ p)]

theorem binaryZeroPairs_subset (p : ℕ) : binaryZeroPairs p ⊆ (binarySeed p).sym2 := by
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl | hq
  · exact Finset.mk_mem_sym2_iff.mpr ⟨binarySeed_zero_mem p,binarySeed_zero_mem p⟩
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
    have hx' := binaryPositive_subset_seed p hx
    exact Finset.mk_mem_sym2_iff.mpr ⟨hx',binarySeed_neg_mem hx'⟩

theorem binaryZeroPairs_sum (p : ℕ) : ∀ q ∈ binaryZeroPairs p, symmetricPairSum q=0 := by
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl | hq
  · simp [symmetricPairSum]
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
    simp [symmetricPairSum]

theorem binary_sumset_card_bound {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    (Sumset (binarySeed p)).card ≤ 2*(Nat.log 2 p)^2+2*Nat.log 2 p+1 := by
  have h := image_card_saving (binarySeed p).sym2 (binaryZeroPairs p) symmetricPairSum 0
    (binaryZeroPairs_subset p) (binaryZeroPairs_sum p)
  rw [← sumset_eq_symmetric_image,Finset.card_sym2,binarySeed_card hp,binaryZeroPairs_card hp] at h
  let L := Nat.log 2 p
  have hL : 1 ≤ L := binary_log_pos (by omega : 2 ≤ p)
  change (Sumset (binarySeed p)).card ≤ (Nat.choose (2*L+1+1) 2)-(L+1)+1 at h
  rw [Nat.choose_two_right] at h
  have heq : 2*L+1+1-1=2*L+1 := by omega
  rw [heq] at h
  have hdiv := Nat.div_mul_le_self ((2*L+1+1)*(2*L+1)) 2
  have hlo : L+1 ≤ ((2*L+1+1)*(2*L+1))/2 := by
    apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr
    nlinarith
  have hcard : (Sumset (binarySeed p)).card+L ≤ ((2*L+1+1)*(2*L+1))/2 := by omega
  change (Sumset (binarySeed p)).card ≤ 2*L^2+2*L+1
  nlinarith only [hdiv,hcard]

theorem binary_sumset_card_le_prime {p : ℕ} [Fact p.Prime] :
    (Sumset (binarySeed p)).card ≤ p := by
  have h := Finset.card_le_univ (Sumset (binarySeed p))
  simpa only [ZMod.card] using h

theorem all_odd_prime_binary_construction {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    Balanced (binarySeed p) ∧ (binarySeed p).card=2*Nat.log 2 p+1 ∧
    NoUniqueSums (Sumset (binarySeed p)) ∧
    (Sumset (binarySeed p)).card ≤ min p (2*(Nat.log 2 p)^2+2*Nat.log 2 p+1) := by
  exact ⟨binarySeed_balanced hp,binarySeed_card hp,balanced_sumset_nus (binarySeed_balanced hp),
    le_min binary_sumset_card_le_prime (binary_sumset_card_bound hp)⟩

end
end Green27

end

/- 26. SmallIntegerModel -/
section

namespace Green27.SmallIntegerModel
open Finset
open scoped BigOperators

theorem scaled_sum_bound {ι : Type*} [Fintype ι]
    (p H : ℕ) (hp : 0<p) (hH : 0<H) (z l : ι → ℤ)
    (hz : ∑ i,|z i|≤H) (hl : ∀ i,(4*H : ℤ)*|l i|<p) :
    4*|∑ i,z i*l i|<p := by
  have htri : |∑ i,z i*l i|≤∑ i,|z i| *|l i| := by
    simpa only [abs_mul] using (abs_sum_le_sum_abs (fun i => z i*l i) univ)
  have hscaled : (4*H : ℤ)*|∑ i,z i*l i|≤(H : ℤ)*(p-1) := by
    calc
      (4*H : ℤ)*|∑ i,z i*l i|≤(4*H : ℤ)*(∑ i,|z i| *|l i|) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
      _ = ∑ i,|z i| *((4*H : ℤ)*|l i|) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        ring
      _ ≤ ∑ i,|z i| *((p : ℤ)-1) := by
        apply sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (by have := hl i; omega) (abs_nonneg _)
      _ = (∑ i,|z i|)*((p : ℤ)-1) := (sum_mul _ _ _).symm
      _ ≤ (H : ℤ)*((p : ℤ)-1) :=
        mul_le_mul_of_nonneg_right hz (by
          have hpz : (0 : ℤ)<p := by exact_mod_cast hp
          omega)
  have hHz : (0 : ℤ)<H := by exact_mod_cast hH
  nlinarith

theorem no_injective_model {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : NoUniqueSums A) (f : A → ℤ) (hinj : Function.Injective f)
    (hcoll : ∀ a b c d : A, (a : G)+b=c+d → f a+f b=f c+f d) : False := by
  classical
  obtain ⟨a,ha⟩ := nus_nonempty hA
  have hne : (univ : Finset A).Nonempty := ⟨⟨a,ha⟩,mem_univ _⟩
  obtain ⟨a,_,hmax⟩ := (univ : Finset A).exists_max_image f hne
  obtain ⟨c,hc,d,hd,heq,hdiff⟩ := hA.2 a a.property a a.property
  have heqf := hcoll a a ⟨c,hc⟩ ⟨d,hd⟩ heq
  have hfc := hmax ⟨c,hc⟩ (mem_univ _)
  have hfd := hmax ⟨d,hd⟩ (mem_univ _)
  have hca : (⟨c,hc⟩ : A)=a := hinj (by linarith)
  have hda : (⟨d,hd⟩ : A)=a := hinj (by linarith)
  exact hdiff (Or.inl ⟨(congrArg Subtype.val hca).symm,(congrArg Subtype.val hda).symm⟩)

theorem small_divisible_zero {p : ℕ} {r : ℤ}
    (hd : (p : ℤ)∣r) (hr : |r|<p) : r=0 := by
  by_contra hne
  have hh := Int.natAbs_le_of_dvd_ne_zero hd hne
  have hh' : (p : ℤ)≤r.natAbs := by exact_mod_cast hh
  have hh'' : (p : ℤ)≤|r| := by simpa using hh'
  omega

theorem no_small_modular_model {p : ℕ} [Fact p.Prime]
    {A : Finset (ZMod p)} (hA : NoUniqueSums A) (f : A → ℤ)
    (t : ZMod p) (ht : t≠0) (hlabel : ∀ a,(f a : ZMod p)=t*(a : ZMod p))
    (hheight : ∀ a,4*|f a|<p) : False := by
  apply no_injective_model hA f
  · intro a b heq
    apply Subtype.ext
    apply mul_left_cancel₀ ht
    rw [← hlabel a,← hlabel b,heq]
  · intro a b c d heq
    let r := f a+f b-f c-f d
    have hr0 : (r : ZMod p)=0 := by
      dsimp only [r]
      push_cast
      rw [hlabel a,hlabel b,hlabel c,hlabel d]
      linear_combination t*heq
    have hd : (p : ℤ)∣r := (ZMod.intCast_zmod_eq_zero_iff_dvd r p).mp hr0
    have htri : |r|≤|f a|+|f b|+|f c|+|f d| := by
      have h1 := abs_sub (f a+f b-f c) (f d)
      have h2 := abs_sub (f a+f b) (f c)
      have h3 := abs_add_le (f a) (f b)
      dsimp [r]
      linarith
    have hr : |r|<p := by
      have := hheight a
      have := hheight b
      have := hheight c
      have := hheight d
      linarith
    have hz := small_divisible_zero hd hr
    dsimp [r] at hz
    linarith

end Green27.SmallIntegerModel

end

/- 27. Green27.Endpoint -/
section

/-!
Endpoint audit for Green27_resolution.tex, Theorem 1.1.
The minimum is defined exactly as in the archived Green27/Minimum.lean.
We use a new namespace so that the audit does not depend on MainLower.
No witness or inequality is assumed in the definition of the minimum.
-/
namespace Green27.Closure
noncomputable section

def m (p : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ A : Finset (ZMod p), NoUniqueSums A ∧ A.card = n}

def FixedUpper : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, p.Prime → 2 < p →
    (m p : ℝ) ≤ C * (Real.log p)^2

def FixedLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, p.Prime → 2 < p →
    ∀ A : Finset (ZMod p), NoUniqueSums A →
      c * (Real.log p)^2 ≤ (A.card : ℝ)

def Theorem11 : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p : ℕ, p.Prime → 2 < p →
    c * (Real.log p)^2 ≤ (m p : ℝ) ∧ (m p : ℝ) ≤ C * (Real.log p)^2

def LargeSetEstimate : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ p : ℕ, p.Prime → 2 < p →
    ∀ A : Finset (ZMod p), NoUniqueSums A → n₀ ≤ A.card →
      Real.log p ≤ K * Real.sqrt A.card

theorem m_le {p : ℕ} {A : Finset (ZMod p)} (hA : NoUniqueSums A) :
    m p ≤ A.card := csInf_le' ⟨A,hA,rfl⟩

theorem attained {p : ℕ} (hprime : p.Prime) (hp : 2 < p) :
    ∃ A : Finset (ZMod p), NoUniqueSums A ∧ A.card = m p := by
  letI : Fact p.Prime := ⟨hprime⟩
  have h := (all_odd_prime_binary_construction hp).2.2.1
  have hne : {n : ℕ | ∃ B : Finset (ZMod p), NoUniqueSums B ∧ B.card = n}.Nonempty :=
    ⟨_, _, h, rfl⟩
  exact Nat.sInf_mem hne

theorem explicit_upper {p : ℕ} (hprime : p.Prime) (hp : 2 < p) :
    (m p : ℝ) ≤ (5 / (Real.log 2)^2) * (Real.log p)^2 := by
  letI : Fact p.Prime := ⟨hprime⟩
  obtain ⟨_, _, hA, bound⟩ := all_odd_prime_binary_construction hp
  have bh := (m_le hA).trans (bound.trans (min_le_right _ _))
  have hl : 1 ≤ Nat.log 2 p := binary_log_pos (by omega : 2 ≤ p)
  have hb : m p ≤ 5*(Nat.log 2 p)^2 := by
    nlinarith
  have hu : (m p : ℝ) ≤ 5 * (Nat.log 2 p : ℝ)^2 := by exact_mod_cast hb
  have hle : (2 : ℝ)^(Nat.log 2 p) ≤ (p : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : p ≠ 0)
  have hx := Real.log_le_log (by positivity) hle
  rw [Real.log_pow] at hx
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv := (le_div_iff₀ h2).mpr hx
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg (Nat.log 2 p) : (0 : ℝ) ≤ _) hdiv 2
  calc
    _ ≤ 5 * (Nat.log 2 p : ℝ)^2 := hu
    _ ≤ 5 * (Real.log p / Real.log 2)^2 :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = _ := by rw [div_pow]; ring

theorem upper_closed : FixedUpper := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨5 / (Real.log 2)^2, by positivity, fun _ hp h => explicit_upper hp h⟩

theorem elementary {p : ℕ} (hprime : p.Prime) {A : Finset (ZMod p)}
    (hA : NoUniqueSums A) : p ≤ 4^A.card := by
  letI : Fact p.Prime := ⟨hprime⟩
  by_contra! bad
  have hcard : 4 ^ Fintype.card A < p := by simpa using bad
  obtain ⟨t, ht, f, he, hs⟩ :=
    FiniteSimultaneousApproximation.exists_small_multiple
      (p := p) (fun a : A => (a : ZMod p)) 4 (by norm_num) hcard
  exact SmallIntegerModel.no_small_modular_model hA f t ht he (by simpa using hs)

theorem elementary_log {p : ℕ} (hprime : p.Prime) {A : Finset (ZMod p)}
    (hA : NoUniqueSums A) : Real.log p ≤ (A.card : ℝ) * Real.log 4 := by
  have hb : (p : ℝ) ≤ (4 : ℝ)^A.card := by exact_mod_cast elementary hprime hA
  have h := Real.log_le_log (by exact_mod_cast hprime.pos) hb
  rwa [Real.log_pow] at h

theorem theorem11_iff_lower : Theorem11 ↔ FixedLower := by
  constructor
  · rintro ⟨c, C, hc, _, h⟩
    refine ⟨c, hc, ?_⟩
    intro p hprime hp A hA
    exact (h p hprime hp).1.trans (by exact_mod_cast m_le hA)
  · rintro ⟨c, hc, h⟩
    obtain ⟨C, hC, hu⟩ := upper_closed
    refine ⟨c, C, hc, hC, ?_⟩
    intro p hprime hp
    obtain ⟨A, hA, hm⟩ := attained hprime hp
    have hl := h p hprime hp A hA
    rw [hm] at hl
    exact ⟨hl, hu p hprime hp⟩

theorem lower_iff_large : FixedLower ↔ LargeSetEstimate := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨(Real.sqrt c)⁻¹, by positivity, 0, ?_⟩
    intro p hprime hp A hA _
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have hs := Real.sqrt_le_sqrt (h p hprime hp A hA)
    rw [Real.sqrt_mul hc.le, Real.sqrt_sq hlog] at hs
    exact (le_inv_mul_iff₀ (Real.sqrt_pos_of_pos hc)).mpr hs
  · rintro ⟨K, hk, N, h⟩
    let D : ℝ := K + (N : ℝ) * Real.log 4
    have l4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hd : 0 < D := by unfold D; positivity
    refine ⟨(D^2)⁻¹, by positivity, ?_⟩
    intro p hprime hp A hA
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have hn : (1:ℝ) ≤ A.card := by exact_mod_cast (show 1 ≤ A.card from le_trans (by decide) hA.1)
    have bound : Real.log p ≤ D * Real.sqrt A.card := by
      by_cases hN : N ≤ A.card
      · have he : K ≤ D := by unfold D; exact le_add_of_nonneg_right (by positivity)
        exact (h p hprime hp A hA hN).trans
          (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))
      · have hle : (A.card:ℝ) ≤ N := by exact_mod_cast (le_of_not_ge hN)
        have hs : (1:ℝ) ≤ Real.sqrt A.card := by simpa using Real.sqrt_le_sqrt hn
        calc
          _ ≤ (A.card:ℝ) * Real.log 4 := elementary_log hprime hA
          _ ≤ (N:ℝ) * Real.log 4 := mul_le_mul_of_nonneg_right hle l4.le
          _ ≤ D := by unfold D; exact le_add_of_nonneg_left hk.le
          _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hs hd.le
    have hs := pow_le_pow_left₀ hlog bound 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hs
    exact (inv_mul_le_iff₀ (by positivity : (0:ℝ) < D^2)).mpr hs

theorem theorem11_iff_large : Theorem11 ↔ LargeSetEstimate :=
  theorem11_iff_lower.trans lower_iff_large

end
end Green27.Closure

#print axioms Green27.all_odd_prime_binary_construction
#print axioms Green27.Closure.explicit_upper
#print axioms Green27.Closure.upper_closed
#print axioms Green27.Closure.attained
#print axioms Green27.Closure.elementary
#print axioms Green27.Closure.elementary_log
#print axioms Green27.Closure.theorem11_iff_lower
#print axioms Green27.Closure.lower_iff_large
#print axioms Green27.Closure.theorem11_iff_large

end

/- 28. Green27.Proposition31 -/
section

/-! Proposition 3.1, with the height allowances and the ambient field fully quantified.
No graph, partition, marking, or approximation hypotheses are required here. -/
namespace Green27.Sparse
open Finset
noncomputable section

theorem Word.raise {G : Type*} [AddCommGroup G] [DecidableEq G]
    {S : Finset G} {h h' : ℕ} {x : G} (e : Word S h x) (le : h ≤ h') :
    Word S h' x := by
  obtain ⟨w,c,a⟩ := e
  exact ⟨w,c.trans le,a⟩

def Representation {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A C S₀ S₁ : Finset G) (h₀ h₁ : ℕ) : Prop :=
  ∀ x ∈ A, ∃ u ∈ C, ∃ v ∈ C, ∃ a b, Word S₀ h₀ a ∧ Word S₁ h₁ b ∧ x=u+v+(a+b)

def FineBounds (n s₀ s₁ h₀ h₁ : ℕ) (K : ℝ) : Prop :=
    (s₀ : ℝ) ≤ K*(n:ℝ)^(1/2-alpha+beta) ∧
    (s₁ : ℝ) ≤ K*(n:ℝ)^(1/2-xi) ∧
    (h₀ : ℝ) ≤ Real.exp (K*(n:ℝ)^beta) ∧
    (h₁ : ℝ) ≤ (n:ℝ)^K

/-- Raising both height caps to at least 1 avoids taking logarithms of zero. -/
theorem standard_bounds {n s₀ s₁ h₀ h₁ : ℕ} {K : ℝ} (hk : 0 < K)
    (hn : 2 ≤ n) (b : FineBounds n s₀ s₁ h₀ h₁ K) :
    Field.Allowance n s₀ s₁ (max h₀ 1) (max h₁ 1) (max K 1) := by
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have npos : (0:ℝ) < n := by linarith
  have pp : (0:ℝ) < max K 1 := lt_of_lt_of_le hk (le_max_left _ _)
  obtain ⟨m0,m1,a0,a1⟩ := b
  refine ⟨le_max_right _ _,by omega,by omega,
    m0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg npos.le _)),
    m1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg npos.le _)),?_,?_⟩
  · apply (Real.log_le_iff_le_exp (by exact_mod_cast (show 0 < max h₀ 1 by omega))).mpr
    rw [Nat.cast_max,Nat.cast_one]
    exact max_le (a0.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg npos.le _))))
      (Real.one_le_exp_iff.mpr (mul_nonneg pp.le (Real.rpow_nonneg npos.le _)))
  · rw [← Real.log_rpow npos]
    apply Real.log_le_log (by exact_mod_cast (show 0 < max h₁ 1 by omega))
    rw [Nat.cast_max,Nat.cast_one]
    exact max_le (a1.trans (Real.rpow_le_rpow_of_exponent_le n1 (le_max_left _ _)))
      (Real.one_le_rpow n1 pp.le)

open Field

/-- All parameters of the finite proof are supplied here. -/
theorem alphabet_large {p : ℕ} [Fact p.Prime]
    {A C S₀ S₁ : Finset (ZMod p)} {h₀ h₁ : ℕ} {K : ℝ}
    (s : Scale A.card) (hk : 0 < K) (hK : max K 1 ≤ (A.card:ℝ)^gap)
    (hn : NoUniqueSums A)
    (hc : (C.card:ℝ) ≤ (A.card:ℝ)^alphabetExp)
    (hb : FineBounds A.card S₀.card S₁.card h₀ h₁ K)
    (rep : Representation A C S₀ S₁ h₀ h₁) :
    Real.log p ≤ (3+4*Real.log 128)*Real.sqrt A.card := by
  classical
  have cl : Cost A.card (C.card:ℝ) alphabetExp := ⟨Nat.cast_nonneg _,hc⟩
  let F := univ.filter (fun f : ZMod p => ∃ a b, Word S₀ (max h₀ 1) a ∧
    Word S₁ (max h₁ 1) b ∧ f=a+b)
  have errors : Errors F S₀ S₁ (max h₀ 1) (max h₁ 1) :=
    fun _ he => (mem_filter.mp he).2
  have rp : ∀ x ∈ A, ∃ u ∈ C, ∃ v ∈ C, x-(u+v) ∈ F := by
    intro x hx
    obtain ⟨u,hu,v,hv,a,b,fa,fb,e⟩ := rep x hx
    exact ⟨u,hu,v,hv,mem_filter.mpr ⟨mem_univ _,a,b,fa.raise (le_max_left _ _),
      fb.raise (le_max_left _ _),by rw [e]; abel⟩⟩
  obtain ⟨cap,steps⟩ := cap_size s cl
  have orig := standard_bounds hk s.big hb
  exact (alphabet_finite hn rp errors orig.pos₀ orig.pos₁ le_rfl
    (qbound s).1 (pbound s).1 (sample_room s cl) (bins_pos s) cap steps
    (rad_bound s)).trans (gain s hK orig cl)

/-- The common constant of the fine-word assumptions precedes all primes,
sets and words. The conclusion has no unspecified lower threshold on n. -/
def Proposition31 : Prop :=
  ∀ K : ℝ, 0 < K → ∃ B : ℝ, 0 < B ∧ ∀ p : ℕ, p.Prime → 2 < p →
    ∀ A C S₀ S₁ : Finset (ZMod p), ∀ h₀ h₁ : ℕ,
      NoUniqueSums A →
      (C.card:ℝ) ≤ (A.card:ℝ)^alphabetExp →
      FineBounds A.card S₀.card S₁.card h₀ h₁ K →
      Representation A C S₀ S₁ h₀ h₁ →
      Real.log p ≤ B * Real.sqrt A.card

theorem proposition31 : Proposition31 := by
  intro K hk
  obtain ⟨N,large⟩ := Scale.huge_for (max K 1)
  let c : ℝ := 3+4*Real.log 128
  have cpos : 0 < c := by
    unfold c; linarith [Real.log_pos (by norm_num : (1:ℝ)<128)]
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨c+N*Real.log 4,by positivity,?_⟩
  intro p hp _ A C S₀ S₁ h₀ h₁ nus hc hb rep
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hn : N ≤ A.card
  · obtain ⟨s,hk'⟩ := large _ hn
    exact (alphabet_large s hk hk' nus hc hb rep).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.sqrt_nonneg _))
  have hle : (A.card:ℝ) ≤ N := by exact_mod_cast le_of_not_ge hn
  have hA : (1:ℝ) ≤ A.card := by exact_mod_cast (show 1 ≤ A.card from le_trans (by decide) nus.1)
  have hs : (1:ℝ) ≤ Real.sqrt A.card := by simpa using Real.sqrt_le_sqrt hA
  calc
    _ ≤ (A.card:ℝ)*Real.log 4 := Green27.Closure.elementary_log hp nus
    _ ≤ (N:ℝ)*Real.log 4 := mul_le_mul_of_nonneg_right hle h4.le
    _ ≤ c+N*Real.log 4 := le_add_of_nonneg_left cpos.le
    _ ≤ _ := by
      simpa using mul_le_mul_of_nonneg_left hs (show 0 ≤ c+N*Real.log 4 by positivity)

end
end Green27.Sparse

#print Green27.Sparse.FineBounds
#print Green27.Sparse.Representation
#print Green27.Sparse.Proposition31
#print axioms Green27.Sparse.alphabet_large
#print axioms Green27.Sparse.proposition31

end

/- 29. Green27.MarkCost -/
section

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

end

/- 30. Green27.MixedSelect -/
section

namespace Green27.Sparse
open Finset

namespace Mixed
variable {V : Type*} [DecidableEq V]
open scoped Classical

def SmallSet (K C B : Finset V) : Prop :=
  B.Nonempty ∧ ((B.card ≤ 1 ∧ B ⊆ K) ∨ (B.card ≤ 2 ∧ B ⊆ C))

def Supply (K C : Finset V) (hit : Finset V → Finset V)
    (i j : V) (W : Finset V) : Prop :=
  ∃ B : Finset V, SmallSet K C B ∧ Disjoint B W ∧
    ∀ M, j ∈ M → B ⊆ M → i ∈ hit M

def Useful (K C : Finset V) (hit : Finset V → Finset V)
    (i : V) (J : Finset V) (P : Finset (Finset V)) : Prop :=
  Set.PairwiseDisjoint (P : Set (Finset V)) id ∧
    ∀ B ∈ P, SmallSet K C B ∧ ∀ M, J ⊆ M → B ⊆ M → i ∈ hit M

theorem columns (S K C : Finset V) (hit : Finset V → Finset V)
    (ne : S.Nonempty) (l : ℕ)
    (wide : ∀ i ∈ S, ∀ W : Finset V, W.card ≤ 2*l →
      S.card ≤ 2*(S.filter fun j => Supply K C hit i j W).card) :
    ∃ (J : Finset V) (P : V → Finset (Finset V)), J.card ≤ l ∧
      (∀ i ∈ S, (P i).card ≤ l ∧ Useful K C hit i J (P i)) ∧
      S.card*l ≤ 2*∑ i ∈ S, (P i).card := by
  classical
  induction l with
  | zero =>
    exact ⟨∅,fun _ => ∅,by simp [Useful]⟩
  | succ l ih =>
    obtain ⟨J,P,cost,ok,total⟩ := ih (fun i hi W h => wide i hi W (by omega))
    let W := fun i => (P i).biUnion id
    have small (i) (hi : i ∈ S) : (W i).card ≤ 2*l := by
      apply le_trans (card_biUnion_le_card_mul _ _ 2 _)
      · rw [mul_comm]; exact Nat.mul_le_mul_left _ (ok i hi).1
      · intro B h
        exact ((ok i hi).2.2 B h).1.2.elim (fun e => e.1.trans (by decide)) (fun e => e.1)
    let avail := fun i j => Supply K C hit i j (W i)
    have many : S.card*S.card ≤ 2*∑ i ∈ S, (S.filter (avail i)).card := by
      rw [mul_sum]
      have h := sum_le_sum (s:=S) (f:=fun _ => S.card)
        (g:=fun i => 2*(S.filter (avail i)).card)
        (fun i hi => wide i hi _ ((small i hi).trans (by omega)))
      simpa using h
    obtain ⟨j,hj,col⟩ := Greedy.incidence S S avail ne many
    have step (i : V) (hi : i ∈ S) : ∃ Q : Finset (Finset V), Q.card ≤ l+1 ∧
        Useful K C hit i (insert j J) Q ∧
        (P i).card + (if avail i j then 1 else 0) ≤ Q.card := by
      have inc (B) (hB : B ∈ P i) : SmallSet K C B ∧
          ∀ M, insert j J ⊆ M → B ⊆ M → i ∈ hit M :=
        ⟨((ok i hi).2.2 B hB).1,fun M h m =>
          ((ok i hi).2.2 B hB).2 _ ((subset_insert _ _).trans h) m⟩
      by_cases av : avail i j
      · rw [if_pos av]
        obtain ⟨B,sz,dis,fire⟩ := av
        have miss : B ∉ P i := by
          intro hb
          obtain ⟨b,hb'⟩ := sz.1
          exact disjoint_left.mp dis hb' (mem_biUnion.mpr ⟨B,hb,hb'⟩)
        refine ⟨insert B (P i),(card_insert_le _ _).trans (Nat.succ_le_succ (ok i hi).1),
          ⟨?_,?_⟩,by rw [card_insert_of_notMem miss]⟩
        · rw [coe_insert,Set.pairwiseDisjoint_insert]
          exact ⟨(ok i hi).2.1,fun t ht _ => (disjoint_biUnion_right B _ id).mp dis t ht⟩
        · intro D h
          rcases mem_insert.mp h with rfl|e
          · exact ⟨sz,fun M hJ hB => fire M (hJ (mem_insert_self _ _)) hB⟩
          exact inc _ e
      · exact ⟨P i,(ok i hi).1.trans (by omega),⟨(ok i hi).2.1,inc⟩,by simp [av]⟩
    choose! Q cq u enough using step
    refine ⟨insert j J,Q,(card_insert_le _ _).trans (by omega),
      fun i hi => ⟨cq i hi,u i hi⟩,?_⟩
    have gain := sum_le_sum enough
    rw [sum_add_distrib,← Greedy.cardif] at gain
    rw [Nat.mul_succ]
    omega
end Mixed
#print axioms Mixed.columns

namespace Mixed
variable {V : Type*} [DecidableEq V] [Fintype V]
open scoped Classical

structure Budget (s k c r q t : ℕ) : Prop where
  pos : 0 < r
  pq : 0 < q
  pt : 0 < t
  simple : k ≤ q*r
  two : c ≤ t*r
  room₁ : (s:ℝ)*q < Real.exp ((r:ℝ)/(q:ℝ)^1)
  room₂ : (s:ℝ)*t < Real.exp ((r:ℝ)/(t:ℝ)^2)

theorem serve (S K C : Finset V) (hit : Finset V → Finset V)
    (size : 4 ≤ S.card) {r q t : ℕ} (cost : Budget S.card K.card C.card r q t)
    (act : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → ∀ W : Finset V, j ∉ hit (insert i W) →
      Supply K C hit i j W) :
    ∃ M : Finset V, M.card ≤ 17*r ∧ S.card ≤ 4*(hit M).card := by
  classical
  have rp := cost.pos
  by_contra! bad
  have wide (i) (hi : i ∈ S) (W : Finset V) (hw : W.card ≤ 2*(8*r)) :
      S.card ≤ 2*(S.filter fun j => Supply K C hit i j W).card := by
    let T := S.filter fun j => Supply K C hit i j W
    have sub : S ⊆ T ∪ insert i (hit (insert i W)) := by
      intro j hj
      by_cases e : j = i
      · exact mem_union_right _ (mem_insert.mpr (Or.inl e))
      by_cases h : j ∈ hit (insert i W)
      · exact mem_union_right _ (mem_insert_of_mem h)
      exact mem_union_left _ (mem_filter.mpr ⟨hj,act i hi j hj e W h⟩)
    have lo := (card_le_card sub).trans (card_union_le _ _)
    have h := bad (insert i W) ((card_insert_le i W).trans (by omega))
    have w := card_insert_le i (hit (insert i W))
    change S.card ≤ 2*T.card
    omega
  obtain ⟨J,P,bj,valid,total⟩ := columns S K C hit (card_pos.mp (by omega)) _ wide
  let U := fun i => (P i).filter fun B => B.card ≤ 1 ∧ B ⊆ K
  let V₂ := fun i => P i \ U i
  let I := S.filter fun i => r ≤ (U i).card
  let I' := S.filter fun i => r ≤ (V₂ i).card
  have u : ∀ i, U i ⊆ P i := fun _ => filter_subset _ _
  have v : ∀ i, V₂ i ⊆ P i := fun _ => sdiff_subset
  have dis (B : V → Finset (Finset V)) (inc : ∀ i, B i ⊆ P i)
      (i) (hi : i ∈ S) : Set.PairwiseDisjoint (↑(B i) : Set (Finset V)) id :=
    fun a ha b hb ne => (valid i hi).2.1 (inc i ha) (inc i hb) ne
  obtain ⟨Y,_,sY,hY⟩ := Selection.hit K I U cost.pq
    (fun _ h => (mem_filter.mp h).2)
    (fun i h => dis U u i (mem_filter.mp h).1)
    (b:=1) (fun _ _ _ h => (mem_filter.mp h).2)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast (card_filter_le _ _ :
      I.card ≤ S.card)) (Nat.cast_nonneg _)) cost.room₁)
  have two (i) (hi : i ∈ I') (B) (hb : B ∈ V₂ i) : B.card ≤ 2 ∧ B ⊆ C := by
    obtain ⟨h,h'⟩ := mem_sdiff.mp hb
    exact (((valid i (mem_filter.mp hi).1).2.2 _ h).1.2).resolve_left
      (fun small => h' (mem_filter.mpr ⟨h,small⟩))
  obtain ⟨Z,_,sZ,hZ⟩ := Selection.hit C I' V₂ cost.pt
    (fun _ h => (mem_filter.mp h).2)
    (fun i h => dis V₂ v i (mem_filter.mp h).1) two
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast (card_filter_le _ _ :
      I'.card ≤ S.card)) (Nat.cast_nonneg _)) cost.room₂)
  have yc := Nat.le_of_mul_le_mul_left (sY.trans cost.simple) cost.pq
  have zc := Nat.le_of_mul_le_mul_left (sZ.trans cost.two) cost.pt
  let M := J ∪ (Y ∪ Z)
  have charge : M.card ≤ 17*r :=
    (card_union_le _ _).trans (by have := card_union_le Y Z; omega)
  have serves (i) (hi : i ∈ S) (h : i ∉ hit M) : (P i).card ≤ 2*r := by
    have a : (U i).card < r := by
      by_contra! fail
      obtain ⟨B,hb,sub⟩ := hY i (mem_filter.mpr ⟨hi,fail⟩)
      exact h (((valid i hi).2.2 _ (u _ hb)).2 M subset_union_left
        (sub.trans (subset_union_left.trans subset_union_right)))
    have b : (V₂ i).card < r := by
      by_contra! fail
      obtain ⟨B,hb,sub⟩ := hZ i (mem_filter.mpr ⟨hi,fail⟩)
      exact h (((valid i hi).2.2 _ (v _ hb)).2 M subset_union_left
        (sub.trans (subset_union_right.trans subset_union_right)))
    have e : (V₂ i).card + (U i).card = (P i).card := card_sdiff_add_card_eq_card (u _)
    omega
  have totalBound : (∑ i ∈ S, (P i).card) ≤ S.card*(2*r)+(hit M).card*(8*r) := by
    have a : ∀ i ∈ S, (P i).card ≤ 2*r + if i ∈ hit M then 8*r else 0 := by
      intro i hi
      by_cases e : i ∈ hit M
      · rw [if_pos e]; exact (valid i hi).1.trans (by omega)
      · rw [if_neg e,add_zero]; exact serves _ hi e
    have b := sum_le_sum a
    rw [sum_add_distrib, ← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at b
    exact b.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (card_le_card (show (S.filter (fun i => i ∈ hit M)) ⊆ hit M from
        fun _ hi => (mem_filter.mp hi).2))) _)
  nlinarith only [total,totalBound,Nat.mul_lt_mul_of_pos_right (bad M charge) rp]

end Mixed
#print axioms Mixed.serve

end Green27.Sparse

end

/- 31. Green27.ExtensionRound -/
section

namespace Green27.Sparse
open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace Frame
open scoped Classical

def Eligible (p : Frame G) (C M D : Finset G) (r : ℕ) (x : G) :=
  p.Given C M (7*r) x ∨ ∃ v ∈ D, v ≠ x ∧ p.Cheap M (7*r) (x-v)

variable {p : Frame G} {A C M D : Finset G} {r : ℕ}

noncomputable def served (p : Frame G) (C M D : Finset G) (r : ℕ) (B : Finset G) :=
    D.filter (p.Eligible C (M ∪ B) D r)

structure Partial (p : Frame G) (A C M D : Finset G) (r : ℕ) : Prop where
  zero : 0 ∈ C
  pos : 1 ≤ r
  covers : ∀ z ∈ A, p.Given C M r z ∨ ∃ d ∈ D, p.Cheap M r (z-d)
  real : ∀ d ∈ D, ∃ z ∈ A, p.Cheap M r (z-d)

def Bridge (p : Frame G) (C M D : Finset G) (r : ℕ) (i j : G)
    (B : Finset G) :=
  Mixed.SmallSet D C B ∧
   ∀ N, B ⊆ N → (j ∈ N → i ∈ p.served C M D r N) ∧
                  (i ∈ N → j ∈ p.served C M D r N)

theorem Eligible.enlarge {B : Finset G} {i : G} (e : p.Eligible C M D r i) :
    p.Eligible C (M ∪ B) D r i := by
  rcases e with h|⟨v,a,b,h⟩
  · exact Or.inl (h.mono Subset.rfl subset_union_left le_rfl)
  exact Or.inr ⟨v,a,b,h.incl subset_union_left le_rfl⟩

theorem bridge_from {i j x : G} (hi : i ∈ D) (hj : j ∈ D)
    (pos : 1 ≤ r) (hx : x ∈ D)
    (e : (∃ w ∈ C, ∃ z ∈ C, p.Cheap M (4*r) (i+j-(x+(w+z)))) ∨
       ∃ v ∈ D, v ≠ i ∧ v ≠ j ∧ p.Cheap M (4*r) (i+j-(x+v))) :
    p.Bridge C M D r i j {x} := by
  refine ⟨⟨singleton_nonempty _,Or.inl ⟨by simp,singleton_subset_iff.mpr hx⟩⟩,?_⟩
  intro N xs
  have a := p.mark (mem_union_right M (singleton_subset_iff.mp xs))
  have move (t u : G) (ht : t ∈ D) (hu : u ∈ N) (sum : t+u=i+j)
      (tv : ∀ v, v ≠ i → v ≠ j → v ≠ t) : t ∈ p.served C M D r N := by
    have shift := a.sub (p.mark (mem_union_right M hu))
    apply mem_filter.mpr
    refine ⟨ht,?_⟩
    rcases e with ⟨w,hw,z,hz,h⟩|⟨v,hv,vi,vj,h⟩
    · refine Or.inl ⟨w,hw,z,hz,?_⟩
      rw [show t-(w+z) = i+j-(x+(w+z))+(x-u) by rw [←sum];abel]
      exact ((h.incl subset_union_left le_rfl).add shift).incl Subset.rfl (by omega)
    · refine Or.inr ⟨v,hv,tv v vi vj,?_⟩
      rw [show t-v=i+j-(x+v)+(x-u) by rw [←sum];abel]
      exact ((h.incl subset_union_left le_rfl).add shift).incl Subset.rfl (by omega)
  exact ⟨fun h => move _ _ hi h rfl (fun _ e _ => e),
    fun h => move _ _ hj h (add_comm j i) (fun _ _ e => e)⟩

theorem four_choice (W : Finset G) {a b c d : G}
    (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hd : d ∈ C) :
    ∃ x ∈ C, ∃ y ∈ C, ∃ z ∈ C, ∃ w ∈ C, a+b+(c+d)=x+y+(z+w) ∧
      ({x,y} ⊆ W ∨ Disjoint ({x,y} : Finset G) W) := by
  have pair (x y : G) (e : x ∈ W ↔ y ∈ W) :
      ({x,y} ⊆ W ∨ Disjoint ({x,y} : Finset G) W) := by
    by_cases h : x ∈ W
    · exact Or.inl (insert_subset h (singleton_subset_iff.mpr (e.mp h)))
    · exact Or.inr (by simp [h,show y ∉ W from mt e.mpr h])
  by_cases ab : a ∈ W ↔ b ∈ W
  · exact ⟨a,ha,b,hb,c,hc,d,hd,rfl,pair a b ab⟩
  by_cases ac : a ∈ W ↔ c ∈ W
  · exact ⟨a,ha,c,hc,b,hb,d,hd,by abel,pair a c ac⟩
  exact ⟨b,hb,c,hc,a,ha,d,hd,by abel,pair b c (by tauto)⟩

theorem bridge_pair {i j x y z w : G} (hi : i ∈ D) (hj : j ∈ D) (pos : 1 ≤ r)
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) (hw : w ∈ C)
    (err : p.Cheap M (4*r) (i+j-(x+y+(z+w)))) : p.Bridge C M D r i j {x,y} := by
  have cap : ({x,y} : Finset G).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  refine ⟨⟨insert_nonempty _ _,Or.inr ⟨cap,insert_subset hx (singleton_subset_iff.mpr hy)⟩⟩,?_⟩
  intro N sub
  have a := p.mark (mem_union_right M (sub (mem_insert_self _ _)))
  have b := p.mark (mem_union_right M (sub (mem_insert_of_mem (mem_singleton_self y))))
  have move (t u : G) (ht : t ∈ D) (hu : u ∈ N) (sum : t+u=i+j) :
      t ∈ p.served C M D r N := by
    have bonus := (a.add b).sub (p.mark (mem_union_right M hu))
    refine mem_filter.mpr ⟨ht,Or.inl ⟨z,hz,w,hw,?_⟩⟩
    rw [show t-(z+w) = i+j-(x+y+(z+w))+(x+y-u) by rw [←sum]; abel]
    exact ((err.incl subset_union_left le_rfl).add bonus).incl Subset.rfl (by omega)
  exact ⟨fun h => move _ _ hi h rfl, fun h => move _ _ hj h (add_comm j i)⟩
end Frame
#print axioms Frame.bridge_pair

namespace Frame
open scoped Classical
variable {p : Frame G} {A C M D : Finset G} {r : ℕ}

def Orders (p : Frame G) (M : Finset G) (r : ℕ) :=
  ∃ t : Turn G, ∀ x, p.Cheap M r x → |t.f x| < 1/4

theorem Partial.action (st : p.Partial A C M D r) (nus : NoUniqueSums A)
    (ord : p.Orders M r) {i j : G} (hi : i ∈ D) (hj : j ∈ D)
    (im : ¬p.Eligible C M D r i) (jm : ¬p.Eligible C M D r j)
    (W : Finset G) (notServed : j ∉ p.served C M D r (insert i W)) :
    Mixed.Supply D C (p.served C M D r) i j W := by
  classical
  obtain ⟨t,sm⟩ := ord
  have peak (x) (hx : x ∈ D) :
      ∃ z ∈ A, p.Cheap M r (z-x) ∧ ∀ w ∈ A, p.Cheap M r (w-x) →
        t.f (w-x) ≤ t.f (z-x) := by
    let S := A.filter fun z => p.Cheap M r (z-x)
    obtain ⟨z,hz,c⟩ := st.real _ hx
    obtain ⟨w,hw,top⟩ := S.exists_max_image (fun w => t.f (w-x))
      ⟨z,mem_filter.mpr ⟨hz,c⟩⟩
    exact ⟨w,(mem_filter.mp hw).1,(mem_filter.mp hw).2,
      fun v hv he => top v (mem_filter.mpr ⟨hv,he⟩)⟩
  obtain ⟨a,ha,fa,ma⟩ := peak _ hi
  obtain ⟨b,hb,fb,mb⟩ := peak _ hj
  obtain ⟨z,hz,w,hw,sum,alt⟩ := nus.2 a ha b hb
  have serve {B : Finset G} (bridge : p.Bridge C M D r i j B)
      (cases : B ⊆ W ∨ Disjoint B W) :
      Mixed.Supply D C (p.served C M D r) i j W := by
    rcases cases with sub|dis
    · exact (notServed ((bridge.2 _ (sub.trans (subset_insert i W))).2 (mem_insert_self _ _))).elim
    exact ⟨B,bridge.1,dis,fun N u v => (bridge.2 N v).1 u⟩
  have cancel {d e : G} (l : p.Cheap M r (z-d)) (k : p.Cheap M r (w-e)) :
      p.Cheap M (4*r) (i+j-(d+e)) := by
    rw [show i+j-(d+e)=z-d+(w-e)-(a-i+(b-j)) by
      rw [sub_add_sub_comm,←sum]; abel]
    exact ((l.add k).sub (fa.add fb)).incl Subset.rfl (by omega)
  have fromMark (d : G) (hd : d ∈ D) (br : p.Bridge C M D r i j {d}) :=
    serve br (by by_cases e : d ∈ W
                 · exact Or.inl (singleton_subset_iff.mpr e)
                 · exact Or.inr (by simp [e]))
  rcases st.covers z hz with ⟨a',aC,b',bC,old⟩|⟨u,hu,zu⟩ <;>
    rcases st.covers w hw with ⟨c',cC,d',dC,old'⟩|⟨v,hv,wv⟩
  · obtain ⟨x,hx,y,hy,z',hz',w',hw',eq,good⟩ := four_choice W aC bC cC dC
    have cost := cancel old old'
    rw [eq] at cost
    exact serve (bridge_pair hi hj st.pos hx hy hz' hw' cost) good
  · have cost := cancel old wv
    rw [add_comm (a'+b') v] at cost
    exact fromMark _ hv (bridge_from hi hj st.pos hv (Or.inl ⟨a',aC,b',bC,cost⟩))
  · exact fromMark _ hu (bridge_from hi hj st.pos hu (Or.inl ⟨c',cC,d',dC,cancel zu old'⟩))
  have ab := cancel zu wv
  have val {x y} (hx : x ∈ A) (hy : y ∈ A) (fx : p.Cheap M r (x-i))
      (fy : p.Cheap M r (y-j)) (e : a+b=x+y) : a=x ∧ b=y :=
    MergedHigh.maximal_offsets t.f t.inj t.four i j a b x y e
      (sm _ fa) (sm _ fb) (sm _ fx) (sm _ fy) (ma x hx fx) (mb y hy fy)
  have vi : v ≠ i := by
    intro e
    subst v
    rw [show i+j-(u+i)=j-u by abel] at ab
    by_cases eq : u=j
    · subst u
      exact alt (Or.inr (val hw hz wv zu (sum.trans (add_comm _ _))))
    exact jm (Or.inr ⟨u,hu,eq,ab.incl Subset.rfl (by omega)⟩)
  have vj : v ≠ j := by
    intro e
    subst v
    rw [show i+j-(u+j)=i-u by abel] at ab
    by_cases eq : u=i
    · subst u
      exact alt (Or.inl (val hz hw zu wv sum))
    exact im (Or.inr ⟨u,hu,eq,ab.incl Subset.rfl (by omega)⟩)
  exact fromMark _ hu (bridge_from hi hj st.pos hu (Or.inr ⟨v,hv,vi,vj,ab⟩))
end Frame
#print axioms Frame.Partial.action

namespace Frame
open scoped Classical
variable [Fintype G] {p : Frame G} {A C M D : Finset G} {r l q t : ℕ}

theorem Partial.step (st : p.Partial A C M D r) (nus : NoUniqueSums A)
    (ord : p.Orders M r) (big : 8 ≤ D.card)
    (budget : Mixed.Budget D.card D.card C.card l q t) :
    ∃ N R : Finset G, N.card ≤ M.card+17*l ∧ 24*R.card ≤ 23*D.card ∧
      p.Partial A C N R (8*r) := by
  classical
  let T := D.filter (p.Eligible C M D r)
  have all : ∃ B : Finset G, B.card ≤ 17*l ∧ D.card ≤ 8*(p.served C M D r B).card := by
    by_cases many : D.card ≤ 8*T.card
    · refine ⟨∅,by simp,?_⟩
      simpa [T,served] using many
    let S := D \ T
    have count : S.card + T.card = D.card := card_sdiff_add_card_eq_card (filter_subset _ _)
    have less : S.card ≤ D.card := card_le_card sdiff_subset
    have lighter : Mixed.Budget S.card D.card C.card l q t := by
      refine ⟨budget.pos,budget.pq,budget.pt,budget.simple,budget.two,?_,?_⟩
      · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr less)
          (Nat.cast_nonneg _)) budget.room₁
      · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr less)
          (Nat.cast_nonneg _)) budget.room₂
    have no (i : G) (h : i ∈ S) : ¬p.Eligible C M D r i :=
      fun e => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,e⟩)
    obtain ⟨B,hb,h⟩ := Mixed.serve S D C (p.served C M D r) (by omega) lighter
      (fun i hi j hj _ => st.action nus ord (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 (no i hi) (no j hj))
    exact ⟨B,hb,by omega⟩
  obtain ⟨B,hb,h⟩ := all
  let U := p.served C M D r B
  let N := M ∪ B
  have sel : ∀ i ∈ U, ∃ y : G, (y=i → p.Given C N (7*r) i) ∧
      (y ≠ i → y ∈ D ∧ p.Cheap N (7*r) (i-y)) := by
    intro i hi
    rcases (mem_filter.mp hi).2 with a|⟨v,hv,b,c⟩
    · exact ⟨i,fun _ => a,fun e => (e rfl).elim⟩
    exact ⟨v,fun e => (b e).elim,fun _ => ⟨hv,c⟩⟩
  choose! next done jump using sel
  obtain ⟨S,hs,c,safe⟩ := Greedy.remove_many U next
  have sub : S ⊆ D := hs.trans (filter_subset _ _)
  have e := card_sdiff_add_card_eq_card sub
  change D.card ≤ 8*U.card at h
  have cost : N.card ≤ M.card + 17*l := (card_union_le _ _).trans (by omega)
  have le : r ≤ 8*r := by omega
  refine ⟨N,D \ S,cost,by omega,st.zero,st.pos.trans le,?_,?_⟩
  · intro z hz
    rcases st.covers z hz with g|⟨x,hx,fine⟩
    · exact Or.inl (g.mono Subset.rfl subset_union_left le)
    have f : p.Cheap N r (z-x) := fine.incl subset_union_left le_rfl
    by_cases ins : x ∈ S
    · rcases safe x ins with same|out
      · left
        have bound := (done x (hs ins) same).translation f
        rwa [show r+7*r=8*r by omega] at bound
      · have diff : next x ≠ x := fun e => out (e.symm ▸ ins)
        obtain ⟨inside,g⟩ := jump x (hs ins) diff
        refine Or.inr ⟨next x,mem_sdiff.mpr ⟨inside,out⟩,?_⟩
        rw [← sub_add_sub_cancel z x (next x)]
        exact (f.add g).incl Subset.rfl (by omega)
    exact Or.inr ⟨x,mem_sdiff.mpr ⟨hx,ins⟩,f.incl Subset.rfl le⟩
  · intro z hz
    obtain ⟨y,hy,b⟩ := st.real _ (mem_sdiff.mp hz).1
    exact ⟨y,hy,b.incl subset_union_left le⟩

end Frame
#print axioms Frame.Partial.step

namespace Frame
variable [Fintype G] {p : Frame G} {A C M D : Finset G} {r l q t : ℕ}

theorem Partial.finishWords (st : p.Partial A C M D r)
    (low : D.card < 8) (bound : C.card + 8 ≤ (A.card:ℝ)^Field.alphabetExp) :
    ∃ C' : Finset G, (C'.card:ℝ) ≤ (A.card:ℝ)^Field.alphabetExp ∧
       Representation A C' p.B (p.S ∪ M) (p.b*r) (p.s*r) := by
  refine ⟨C ∪ D, le_trans ?_ bound,?_⟩
  · exact_mod_cast ((card_union_le C D).trans (by omega) : (C ∪ D).card ≤ C.card + 8)
  intro x hx
  have ok : p.Given (C ∪ D) M r x := by
    rcases st.covers _ hx with h|⟨v,hv,c⟩
    · exact h.mono subset_union_left Subset.rfl le_rfl
    exact ⟨v,mem_union_right _ hv,0,mem_union_left _ st.zero,by simpa using c⟩
  obtain ⟨u,hu,v,hv,a,b,fa,fb,e⟩ := ok
  exact ⟨u,hu,v,hv,a,b,fa,fb,by rw [← e]; abel⟩

theorem Partial.iter (nus : NoUniqueSums A) (h : ℕ)
    (st : p.Partial A C M D r) (lim : D.card*23^h < 8*24^h)
    (budget : Mixed.Budget D.card D.card C.card l q t)
    (order : ∀ N : Finset G, N.card ≤ M.card + h*(17*l) → p.Orders N (r*8^h)) :
    ∃ N R : Finset G, N.card ≤ M.card + h*(17*l) ∧ R.card < 8 ∧
      p.Partial A C N R (r*8^h) := by
  induction h generalizing r M D with
  | zero =>
    simp only [pow_zero,mul_one,zero_mul,add_zero] at *
    exact ⟨M,D,le_rfl,lim,st⟩
  | succ j ih =>
    have stepPow : r ≤ r*8^(j+1) := Nat.le_mul_of_pos_right _ (by positivity)
    by_cases lt : D.card < 8
    · refine ⟨M,D,by omega,lt,st.zero,st.pos.trans stepPow,?_,?_⟩
      · intro x hx
        rcases st.covers _ hx with a|⟨y,hy,b⟩
        · exact Or.inl (a.mono Subset.rfl Subset.rfl stepPow)
        exact Or.inr ⟨y,hy,b.incl Subset.rfl stepPow⟩
      · intro y hy
        obtain ⟨z,hz,f⟩ := st.real _ hy
        exact ⟨z,hz,f.incl Subset.rfl stepPow⟩
    obtain ⟨t₀,ok⟩ := order M (by omega)
    have ord : p.Orders M r :=
      ⟨t₀,fun x hx => ok x (hx.incl Subset.rfl stepPow)⟩
    obtain ⟨N,R,cost,shrink,new⟩ := st.step nus ord (le_of_not_gt lt) budget
    have count : R.card*23^j < 8*24^j := by
      rw [pow_succ,pow_succ] at lim
      suffices e : 24*(R.card*23^j) < 24*(8*24^j) by omega
      nlinarith only [lim,Nat.mul_le_mul_right (23^j) shrink]
    have le : R.card ≤ D.card := by omega
    have budget' : Mixed.Budget R.card R.card C.card l q t := by
      refine ⟨budget.pos,budget.pq,budget.pt,le.trans budget.simple,budget.two,?_,?_⟩
      · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le)
          (Nat.cast_nonneg _)) budget.room₁
      · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le)
          (Nat.cast_nonneg _)) budget.room₂
    rw [show r*8^(j+1) = 8*r*8^j by rw [pow_succ];ring, Nat.succ_mul] at order ⊢
    obtain ⟨N',R',cn,cr,e⟩ := ih new count budget' (fun X c => order X (by omega))
    exact ⟨N',R',by omega,cr,e⟩

end Frame
#print axioms Frame.Partial.iter
#print axioms Frame.Partial.finishWords

end Green27.Sparse

end

/- 32. Green27.ExtensionSize -/
section

namespace Green27.Sparse
open Finset

namespace Extend
noncomputable section
open Field
variable {n : ℕ}

def steps (n : ℕ) : ℕ := ⌈25 * Real.log (n:ℝ)⌉₊
def R (n : ℕ) : ℕ := up n (1/2 - beta/4)
def Q₁ (n : ℕ) : ℕ := up n (1/2 - beta/2)
def Q₂ (n : ℕ) : ℕ := up n 0.001

theorem step_size (s : Scale n) :
    n*23^(steps n) < 24^(steps n) ∧
    (steps n:ℝ) ≤ 27*Real.log n ∧ Cost n (steps n) (3*gap) := by
  have vp : (1:ℝ)/2 ≤ Real.log n := by
    have k := Real.log_le_sub_one_of_pos (inv_pos.mpr (by norm_num : (0:ℝ)<2))
    rw [Real.log_inv] at k
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast s.big : (2:ℝ) ≤ n)]
  have low : 25*Real.log n ≤ (steps n:ℝ) := Nat.le_ceil _
  have hi : (steps n:ℝ) < 25*Real.log n+1 := Nat.ceil_lt_add_one (by linarith)
  have bound : (steps n:ℝ) ≤ 27*Real.log n := by linarith
  refine ⟨geom_round (by have := s.big;omega) (by linarith),bound,Nat.cast_nonneg _,?_⟩
  exact bound.trans (((s.const (by norm_num : (0:ℝ)≤27) (by norm_num)).prod s.log_cost s).up
      s (by norm_num [gap])).2

theorem room_gen (s : Scale n) {m q r b : ℕ} (mp : (m:ℝ) ≤ (n:ℝ))
    (qp : 0 < q) {a d : ℝ} (qsmall : Cost n q a) (aq : a ≤ 1)
    (rlarge : (n:ℝ)^d ≤ r) (gap' : (gap+2*gap)+a*b < d) :
    (m:ℝ)*q < Real.exp ((r:ℝ)/(q:ℝ)^b) := by
  have np := s.pos
  have u : (q:ℝ) ≤ n := by simpa using (qsmall.up s aq).2
  refine lt_of_le_of_lt (mul_le_mul mp u (Nat.cast_nonneg _) np.le) ?_
  apply (Real.log_lt_iff_lt_exp (by positivity : (0:ℝ)< (n:ℝ)*n)).mp
  rw [Real.log_mul np.ne' np.ne',← two_mul,lt_div_iff₀ (by positivity : (0:ℝ)<(q:ℝ)^b)]
  have c := (s.const (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).prod s.log_cost s
  exact lt_of_le_of_lt (c.prod (qsmall.times b s) s).2
    (lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt s.lt gap') rlarge)

theorem for_rounds {m c : ℕ} (s : Scale n) (sm : (m:ℝ) ≤ (n:ℝ)^(1-beta))
    (sc : (c:ℝ) ≤ (n:ℝ)^(0.50002:ℝ)) :
    Mixed.Budget m m (c+1) (R n) (Q₁ n) (Q₂ n) ∧
    m*23^(steps n) < 8*24^(steps n) ∧
    ((c+1:ℕ):ℝ)+8 ≤ (n:ℝ)^alphabetExp ∧
    ((steps n * (17*R n):ℕ):ℝ) ≤ (n:ℝ)^(1/2-xi) := by
  have mp : (m:ℝ) ≤ (n:ℝ) := by
    have b := Real.rpow_le_rpow_of_exponent_le s.lt.le (show (1:ℝ)-beta ≤ 1 by norm_num [beta])
    rw [Real.rpow_one] at b
    exact sm.trans b
  obtain ⟨a,b,e⟩ := s.round (a:=1/2-beta/4) (by norm_num [beta])
  obtain ⟨x,y,l⟩ := s.round (a:=1/2-beta/2) (by norm_num [beta])
  obtain ⟨z,w,j⟩ := s.round (a:=0.001) (by norm_num)
  have cr : Cost n c 0.50002 := ⟨Nat.cast_nonneg _,sc⟩
  have cp := cr.sum (s.const (by norm_num : (0:ℝ)≤1) (by norm_num))
    s (d:=0.50003) (by norm_num [gap]) (by norm_num [gap])
  refine ⟨⟨a,x,z,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · have f := sm.trans (Real.rpow_le_rpow_of_exponent_le s.lt.le
      (show (1:ℝ)-beta ≤ (1/2-beta/2)+(1/2-beta/4) by norm_num [beta]))
    rw [Real.rpow_add s.pos] at f
    exact_mod_cast f.trans (mul_le_mul y b (Real.rpow_nonneg s.pos.le _)
      (Nat.cast_nonneg _))
  · have f := (cp.up s (show (0.50003:ℝ) ≤ 0.001+(1/2-beta/4) by norm_num [beta])).2
    rw [Real.rpow_add s.pos] at f
    exact_mod_cast f.trans (mul_le_mul w b (Real.rpow_nonneg s.pos.le _) (Nat.cast_nonneg _))
  · exact room_gen s mp x l (by norm_num [gap,beta]) b (by norm_num [gap,beta])
  · exact room_gen s mp z j (by norm_num [gap]) b (by norm_num [gap,beta])
  · have le : m ≤ n := by exact_mod_cast mp
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ le)
      ((step_size s).1.trans_le (Nat.le_mul_of_pos_left _ (by norm_num)))
  · push_cast
    exact (cp.sum (s.const (by norm_num : (0:ℝ)≤8) (by norm_num)) s
      (d:=alphabetExp) (by norm_num [alphabetExp,gap]) (by norm_num [alphabetExp,gap])).2
  · push_cast
    have k := s.const (by norm_num : (0:ℝ)≤17) (by norm_num)
    exact (((step_size s).2.2.prod (k.prod e s) s).up s (by norm_num [xi,beta,gap])).2

end
end Extend
#print axioms Extend.for_rounds

namespace Extend
open Field
variable {p : ℕ} [Fact p.Prime]
variable {n : ℕ} {F : Frame (ZMod p)} {K : ℝ}

theorem height_bound {h r : ℕ} (s : Scale n) (hp : 0 < h) (rp : 0 < r)
    (le : r ≤ 8^(steps n)) :
    Real.log ((h*r:ℕ):ℝ) ≤ Real.log h + 189*Real.log n := by
  have u := Real.log_le_log (by exact_mod_cast rp : (0:ℝ) < r)
    (show (r:ℝ) ≤ (8:ℝ)^(steps n) by exact_mod_cast le)
  rw [Real.log_pow] at u
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  have a : Real.log 8 ≤ 7 := (Real.log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < 8)).trans (by norm_num)
  linarith only [u,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (steps n) :
     (0:ℝ) ≤ _),(step_size s).2.1]

theorem enlarge {M : Finset (ZMod p)} {r : ℕ} (s : Scale n)
    (b : Allowance n F.B.card F.S.card F.b F.s K) (rp : 0 < r) (le : r ≤ 8^(steps n))
    (mc : M.card ≤ steps n * (17*R n)) :
    Allowance n F.B.card (F.S ∪ M).card (F.b*r) (F.s*r) (K+200) := by
  have rb : Cost n (R n) (1/2-beta/4+gap) :=
    (s.round (a:=1/2-beta/4) (by norm_num [beta])).2.2
  have k := s.const (by norm_num : (0:ℝ) ≤ 17) (by norm_num)
  have extra : (M.card:ℝ) ≤ (n:ℝ)^(1/2-xi) := by
    have p : (M.card:ℝ) ≤ (steps n:ℝ)*(17*R n) := by exact_mod_cast mc
    exact p.trans (((step_size s).2.2.prod (k.prod rb s) s).up s (by norm_num [xi,beta,gap])).2
  have hc : ((F.S ∪ M).card:ℝ) ≤ (F.S.card:ℝ)+M.card := by
    exact_mod_cast card_union_le F.S M
  have l := (s.log_cost.up s (show 2*gap ≤ beta by norm_num [beta,gap])).2
  refine ⟨by linarith [b.one],Nat.mul_pos b.pos₀ rp,Nat.mul_pos b.pos₁ rp,?_,?_,?_,?_⟩
  · exact b.marks₀.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg s.pos.le _))
  · linarith only [b.marks₁,hc,extra,Nat.cast_nonneg M.card (α:=ℝ)]
  · linarith only [height_bound s b.pos₀ rp le,b.log₀,l,s.log_cost.1]
  · linarith only [height_bound s b.pos₁ rp le,b.log₁,s.log_cost.1]

theorem order {M : Finset (ZMod p)} {r : ℕ} (s : Scale n)
    (hk : K+200 ≤ (n:ℝ)^gap) (b : Allowance n F.B.card F.S.card F.b F.s K)
    (rp : 0 < r) (le : r ≤ 8^(steps n))
    (mc : M.card ≤ steps n * (17*R n))
    (large : (3+4*Real.log 128)*Real.sqrt n < Real.log p) : F.Orders M r := by
  classical
  let U := univ.filter (F.Cheap M r)
  have b' := enlarge s b rp le mc
  have err : Errors U F.B (F.S ∪ M) (F.b*r) (F.s*r) := fun z hz => (mem_filter.mp hz).2
  have cl : Cost n (0:ℕ) alphabetExp :=
    by simp [Cost,Real.rpow_nonneg s.pos.le]
  obtain ⟨t,_,small,_,_⟩ := Field.tests (C:=∅) (k:=Q n) err b'.pos₀ b'.pos₁
    (qbound s).1 (bins_pos s) (S:=∅) (by simp) (H:=∅) (by simp)
    (M:=∅) (by simp) ((gain s hk b' cl).trans_lt large)
  refine ⟨t,?_⟩
  intro x hx
  have one : 1 ≤ Raw.height (Q n) := by
    unfold Raw.height
    exact le_add_of_le_of_nonneg (by norm_num) (by positivity)
  have inside : x ∈ scaled (U ∪ ∅) (Raw.height (Q n)) := by
    apply in_scaled.mpr
    intro t _ δ hd test
    have a : x ∈ U := mem_filter.mpr ⟨mem_univ _,hx⟩
    exact (test _ (mem_union_left _ a)).trans (le_mul_of_one_le_left hd one)
  have w := small x inside
  have rad := rad_bound s
  have pow : (1:ℝ) ≤ 8^(rounds n) := one_le_pow₀ (by norm_num)
  nlinarith only [abs_nonneg (t.f x),w,pow,rad]

end Extend
#print axioms Extend.order

end Green27.Sparse

end

/- 33. Green27.Extension41 -/
section

namespace Green27.Sparse
open Finset

open Field
noncomputable section

/-- The ordinary part may use arbitrary centres. Overlaps are allowed.
The first disjunct holds with the two original fine-error lists. -/
def PartialRepresentation {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A C D S₀ S₁ : Finset G) (h₀ h₁ : ℕ) : Prop :=
  ∀ z ∈ A,
    (∃ u ∈ C, ∃ v ∈ C, ∃ a b, Word S₀ h₀ a ∧ Word S₁ h₁ b ∧ z=u+v+(a+b)) ∨
    (∃ x ∈ D, ∃ a b, Word S₀ h₀ a ∧ Word S₁ h₁ b ∧ z=x+(a+b))

theorem partial_init {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A C D S₀ S₁ : Finset G} {h₀ h₁ : ℕ} (rep : PartialRepresentation A C D S₀ S₁ h₀ h₁)
    (F : Frame G) (hF : F.B = S₀) (hS : F.S = S₁) (b : h₀ ≤ F.b) (c : h₁ ≤ F.s) :
    ∃ R ⊆ D, F.Partial A (insert 0 C) ∅ R 1 := by
  classical
  let R := D.filter (fun x => ∃ z ∈ A, F.Cheap ∅ 1 (z-x))
  have fine {x y a b' : G} (e : x=y+(a+b')) (u : Word S₀ h₀ a) (v : Word S₁ h₁ b') :
      F.Cheap ∅ 1 (x-y) := by
    unfold Frame.Cheap
    simp only [mul_one,union_empty,hF,hS]
    exact ⟨a,b',u.raise b,v.raise c,by rw [e];abel⟩
  refine ⟨R,filter_subset _ _,mem_insert_self _ _,le_rfl,?_,fun _ h => (mem_filter.mp h).2⟩
  intro z hz
  rcases rep _ hz with ⟨u,hu,v,hv,a,b',ha,hb,e⟩|⟨x,hx,a,b',ha,hb,e⟩
  · exact Or.inl ⟨u,mem_insert_of_mem hu,v,mem_insert_of_mem hv,fine e ha hb⟩
  · exact Or.inr ⟨x,mem_filter.mpr ⟨hx,z,hz,fine e ha hb⟩,fine e ha hb⟩

theorem extension_large {p : ℕ} [Fact p.Prime] {A C D S₀ S₁ : Finset (ZMod p)}
    {h₀ h₁ : ℕ} {K : ℝ}
    (s : Scale A.card) (hk : 0 < K) (hK : max K 1 + 200 ≤ (A.card:ℝ)^gap)
    (nus : NoUniqueSums A)
    (hc : (C.card:ℝ) ≤ (A.card:ℝ)^(0.50002:ℝ))
    (hd : (D.card:ℝ) ≤ (A.card:ℝ)^(1-beta))
    (hb : FineBounds A.card S₀.card S₁.card h₀ h₁ K)
    (rep : PartialRepresentation A C D S₀ S₁ h₀ h₁) :
    Real.log p ≤ (3+4*Real.log 128)*Real.sqrt A.card := by
  by_contra! large
  let F : Frame (ZMod p) := ⟨S₀,S₁,max h₀ 1,max h₁ 1,by omega,by omega⟩
  obtain ⟨U,sub,st⟩ := partial_init rep F rfl rfl (le_max_left _ _) (le_max_left _ _)
  have allow : Allowance A.card F.B.card F.S.card F.b F.s (max K 1) :=
    standard_bounds hk s.big hb
  obtain ⟨budget,steps,space,_⟩ := Extend.for_rounds s
    ((Nat.cast_le.mpr (card_le_card sub)).trans hd) hc
  have size : (insert 0 C).card ≤ C.card+1 := card_insert_le _ _
  have bu : Mixed.Budget U.card U.card (insert 0 C).card
      (Extend.R A.card) (Extend.Q₁ A.card) (Extend.Q₂ A.card) :=
    { budget with two := size.trans budget.two }
  have ord : ∀ M : Finset (ZMod p), M.card ≤ (∅ : Finset (ZMod p)).card +
      Extend.steps A.card*(17*Extend.R A.card) →
      F.Orders M (1*8^(Extend.steps A.card)) := by
    intro M hm
    rw [one_mul]
    exact Extend.order s hK allow (by positivity) le_rfl (by simpa using hm) large
  obtain ⟨N,R,cost,low,rem⟩ := Frame.Partial.iter nus _ st steps bu ord
  rw [one_mul] at rem
  have amount : ((insert 0 C).card:ℝ)+8 ≤ (A.card:ℝ)^alphabetExp :=
    le_trans (add_le_add (Nat.cast_le.mpr size) le_rfl) space
  obtain ⟨C',hc',words⟩ := rem.finishWords low amount
  have final := Extend.enlarge s allow (by positivity : 0 < 8^(Extend.steps A.card)) le_rfl
    (M:=N) (by simpa using cost)
  have origin : FineBounds A.card F.B.card (F.S ∪ N).card
      (F.b * 8^(Extend.steps A.card)) (F.s * 8^(Extend.steps A.card)) (max K 1+200) := by
    refine ⟨final.marks₀,final.marks₁,?_,?_⟩
    · exact (Real.log_le_iff_le_exp (by exact_mod_cast final.pos₀)).mp final.log₀
    · have log := final.log₁
      rw [← Real.log_rpow s.pos] at log
      exact (Real.log_le_log_iff (by exact_mod_cast final.pos₁)
        (Real.rpow_pos_of_pos s.pos _)).mp log
  have Kpos : (0:ℝ)<max K 1+200 := by linarith [le_max_right K (1:ℝ)]
  have kmax := max_eq_left (show (1:ℝ) ≤ max K 1+200 by linarith [le_max_right K (1:ℝ)])
  exact large.not_ge (alphabet_large s Kpos (by rw [kmax];exact hK) nus hc' origin words)

def Extension41 : Prop :=
  ∀ K : ℝ, 0 < K → ∃ B : ℝ, 0 < B ∧ ∀ p : ℕ, p.Prime → 2 < p →
    ∀ A C D S₀ S₁ : Finset (ZMod p), ∀ h₀ h₁ : ℕ,
      NoUniqueSums A →
      (C.card:ℝ) ≤ (A.card:ℝ)^(0.50002:ℝ) →
      (D.card:ℝ) ≤ (A.card:ℝ)^(1-beta) →
      FineBounds A.card S₀.card S₁.card h₀ h₁ K →
      PartialRepresentation A C D S₀ S₁ h₀ h₁ →
      Real.log p ≤ B * Real.sqrt A.card

theorem extension41 : Extension41 := by
  intro K hk
  obtain ⟨N,large⟩ := Scale.huge_for (max K 1+200)
  let c : ℝ := 3+4*Real.log 128
  have cpos : 0 < c := by
    unfold c; linarith [Real.log_pos (by norm_num : (1:ℝ)<128)]
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨c+N*Real.log 4,by positivity,?_⟩
  intro p hp _ A C D S₀ S₁ h₀ h₁ nus hc hd hb rep
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hn : N ≤ A.card
  · obtain ⟨s,hk'⟩ := large _ hn
    exact (extension_large s hk hk' nus hc hd hb rep).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.sqrt_nonneg _))
  have hle : (A.card:ℝ) ≤ N := by exact_mod_cast le_of_not_ge hn
  have hA : (1:ℝ) ≤ A.card := by exact_mod_cast (show 1 ≤ A.card from le_trans (by decide) nus.1)
  have hs : (1:ℝ) ≤ Real.sqrt A.card := by simpa using Real.sqrt_le_sqrt hA
  calc
    _ ≤ (A.card:ℝ)*Real.log 4 := Green27.Closure.elementary_log hp nus
    _ ≤ (N:ℝ)*Real.log 4 := mul_le_mul_of_nonneg_right hle h4.le
    _ ≤ c+N*Real.log 4 := le_add_of_nonneg_left cpos.le
    _ ≤ _ := by
      simpa using mul_le_mul_of_nonneg_left hs (show 0 ≤ c+N*Real.log 4 by positivity)
end

#print Green27.Sparse.Extension41
#print axioms Green27.Sparse.extension41

end Green27.Sparse

end

/- 34. Green27.TableSetup -/
section

namespace Green27.Sparse
open Finset

namespace Tab
open scoped Classical

theorem rotate {V : Type*} [DecidableEq V] (S : Finset V) :
    ∃ g : V → V, (∀ x ∈ S, g x ∈ S) ∧ Set.InjOn g ↑S ∧
       (∀ x ∈ S, g x = x → S.card ≤ 1) := by
  classical
  by_cases low : S.card ≤ 1
  · exact ⟨id,fun _ e => e,fun _ _ _ _ e => e,fun _ _ _ => low⟩
  letI : NeZero S.card := ⟨by omega⟩
  let E : S ≃ ZMod S.card := Fintype.equivOfCardEq (by rw [ZMod.card,Fintype.card_coe])
  let f := fun x : V => if e : x ∈ S then (E.symm (E ⟨x,e⟩+1)).val else x
  have eq (x : V) (e : x ∈ S) : f x = (E.symm (E ⟨x,e⟩+1)).val := by simp [f,e]
  refine ⟨f,fun x e => by rw [eq x e]; exact Subtype.property _,?_,?_⟩
  · intro x hx y hy h
    rw [eq _ hx,eq _ hy] at h
    have e := E.symm.injective (Subtype.ext h)
    exact congrArg Subtype.val (E.injective (add_right_cancel e))
  · intro x hx e
    rw [eq _ hx] at e
    have h : E.symm (E ⟨x,hx⟩+1) = ⟨x,hx⟩ := Subtype.ext e
    have k := congrArg E h
    rw [Equiv.apply_symm_apply] at k
    have hone : (1:ZMod S.card) = 0 := add_left_cancel (k.trans (add_zero _).symm)
    have dvd := (ZMod.natCast_eq_zero_iff 1 S.card).mp (by simpa using hone)
    exact Nat.le_of_dvd (by decide) dvd

theorem cycle_map {V W : Type*} [DecidableEq V] [DecidableEq W]
    (I : Finset V) (f : V → W) :
    ∃ c : V → V, (∀ x ∈ I, c x ∈ I ∧ f (c x)=f x) ∧ Set.InjOn c ↑I ∧
      (∀ x ∈ I, c x=x → ∀ y ∈ I, f y=f x → y=x) := by
  classical
  let fibre := fun w => I.filter fun x => f x=w
  choose g inside inj fixed using fun w => rotate (fibre w)
  have mem (x) (hx : x ∈ I) : x ∈ fibre (f x) := mem_filter.mpr ⟨hx,rfl⟩
  let c := fun x => g (f x) x
  have keeps (x) (hx : x ∈ I) : c x ∈ I ∧ f (c x)=f x :=
    mem_filter.mp (inside _ x (mem x hx))
  refine ⟨c,keeps,?_,?_⟩
  · intro x hx y hy h
    have eq := (keeps _ hx).2.symm.trans ((congrArg f h).trans (keeps _ hy).2)
    unfold c at h
    rw [eq] at h
    exact inj (f y) (x₁:=x) (show x ∈ fibre (f y) from mem_filter.mpr ⟨hx,eq⟩) (mem y hy) h
  · intro x hx fix y hy he
    exact card_le_one.mp (fixed _ x (mem _ hx) fix) y (mem_filter.mpr ⟨hy,he⟩) x (mem _ hx)

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Both orientations of an input share an ordered output.
We keep a constant bound per ordered output instead of sorting it. -/
structure Table (G : Type*) [AddCommGroup G] [DecidableEq G] where
  D : Finset G
  f : G → G → G × G
  sym : ∀ i j, f i j = f j i
  output : ∀ i ∈ D, ∀ j ∈ D, f i j ∈ D ×ˢ D
  different : ∀ i ∈ D, ∀ j ∈ D, ¬SamePair i j (f i j).1 (f i j).2
  capacity : ∀ u v, ((D ×ˢ D).filter fun t => f t.1 t.2 = (u,v)).card ≤ 4

/-- The equality in a row has only the initial fine error. -/
def Accurate (T : Table G) (p : Frame G) (M : Finset G) (r : ℕ) :=
  ∀ i ∈ T.D, ∀ j ∈ T.D, p.Cheap M r (i+j-((T.f i j).1+(T.f i j).2))

def rawPair (D : Finset G) (f : G × G → G × G) (p : Frame G)
    (M : Finset G) (r : ℕ) :=
  ∀ i ∈ D, ∀ j ∈ D, f (i,j) ∈ D ×ˢ D ∧ ¬SamePair i j (f (i,j)).1 (f (i,j)).2 ∧
    p.Cheap M (4*r) (i+j-((f (i,j)).1+(f (i,j)).2))

structure Stage (p : Frame G) (A M D : Finset G) (r : ℕ) : Prop where
  pos : 1 ≤ r
  cover : ∀ z ∈ A, ∃ i ∈ D, p.Cheap M r (z-i)
  supports : ∀ i ∈ D, ∃ z ∈ A, p.Cheap M r (z-i)

theorem stage_rows {A M D : Finset G} {p : Frame G} {r : ℕ}
    (nus : NoUniqueSums A) (s : Stage p A M D r) (ord : p.Orders M r) :
    ∃ f, rawPair D f p M r := by
  classical
  obtain ⟨t,sm⟩ := ord
  have peak (x) (hx : x ∈ D) :
      ∃ z ∈ A, p.Cheap M r (z-x) ∧ ∀ w ∈ A, p.Cheap M r (w-x) →
        t.f (w-x) ≤ t.f (z-x) := by
    let S := A.filter fun z => p.Cheap M r (z-x)
    obtain ⟨z,hz,c⟩ := s.supports _ hx
    obtain ⟨w,hw,top⟩ := S.exists_max_image (fun w => t.f (w-x))
      ⟨z,mem_filter.mpr ⟨hz,c⟩⟩
    exact ⟨w,(mem_filter.mp hw).1,(mem_filter.mp hw).2,
      fun v hv he => top v (mem_filter.mpr ⟨hv,he⟩)⟩
  have existsRule (ij : G × G) (inside : ij ∈ D ×ˢ D) :
      ∃ t : G × G, t ∈ D ×ˢ D ∧ ¬SamePair ij.1 ij.2 t.1 t.2 ∧
        p.Cheap M (4*r) (ij.1+ij.2-(t.1+t.2)) := by
    rcases ij with ⟨i,j⟩
    obtain ⟨hi,hj⟩ := mem_product.mp inside
    obtain ⟨a,ha,fa,ma⟩ := peak _ hi
    obtain ⟨b,hb,fb,mb⟩ := peak _ hj
    obtain ⟨z,hz,w,hw,he,hd⟩ := nus.2 a ha b hb
    obtain ⟨u,hu,zu⟩ := s.cover z hz
    obtain ⟨v,hv,wv⟩ := s.cover w hw
    have val {x y} (hx : x ∈ A) (hy : y ∈ A) (fx : p.Cheap M r (x-i))
        (fy : p.Cheap M r (y-j)) (e : a+b=x+y) : a=x ∧ b=y :=
      MergedHigh.maximal_offsets t.f t.inj t.four i j a b x y e
        (sm _ fa) (sm _ fb) (sm _ fx) (sm _ fy) (ma x hx fx) (mb y hy fy)
    refine ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,?_,?_⟩
    · change ¬ SamePair i j u v
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact hd (Or.inl (val hz hw zu wv he))
      · exact hd (Or.inr (val hw hz wv zu (he.trans (add_comm _ _))))
    · change p.Cheap M (4*r) (i+j-(u+v))
      rw [show i+j-(u+v)=z-u+(w-v)-(a-i+(b-j)) by rw [sub_add_sub_comm,←he]; abel]
      exact ((zu.add wv).sub (fa.add fb)).incl Subset.rfl (by omega)
  choose! f hf using existsRule
  exact ⟨f,fun i hi j hj => hf _ (mem_product.mpr ⟨hi,hj⟩)⟩
end Tab
#print axioms Tab.stage_rows
#print axioms Tab.cycle_map

namespace Tab
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

noncomputable def canon [Fintype G] (t : G × G) : G × G :=
  if Fintype.equivFin G t.1 ≤ Fintype.equivFin G t.2 then t else t.swap

theorem canon_cases [Fintype G] (t : G × G) : canon t = t ∨ canon t = t.swap := by
  unfold canon
  split <;> simp

theorem canon_swap [Fintype G] (x y : G) : canon (x,y) = canon (y,x) := by
  rcases lt_trichotomy (Fintype.equivFin G x) (Fintype.equivFin G y) with a|a|a
  · simp [canon,a.le,not_le.mpr a]
  · rw [(Fintype.equivFin G).injective a]
  · simp [canon,a.le,not_le.mpr a]

theorem canon_same [Fintype G] {s t : G × G} (e : SamePair s.1 s.2 t.1 t.2) :
    canon s = canon t := by
  rcases s with ⟨x,y⟩
  rcases t with ⟨z,w⟩
  change SamePair x y z w at e
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact canon_swap _ _

theorem canon_ok [Fintype G] {D : Finset G} (s : G × G) (h : s ∈ (D ×ˢ D).image canon) :
    s ∈ D ×ˢ D ∧ canon s = s := by
  obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp h
  rcases canon_cases (x,y) with e|e
  · rw [e]; exact ⟨hx,e⟩
  · rw [e]
    exact ⟨mem_product.mpr (mem_product.mp hx).symm,(canon_swap _ _).symm.trans e⟩

theorem canon_cap [Fintype G] (S : Finset (G × G)) (a : G × G) :
    (S.filter (fun t => canon t=a)).card ≤ 2 := by
  have sub : (S.filter (fun t => canon t=a)) ⊆ {a,a.swap} := by
    intro t ht
    have eq := (mem_filter.mp ht).2
    rw [mem_insert,mem_singleton,←eq]
    rcases canon_cases t with e|e
    · exact Or.inl e.symm
    · exact Or.inr (by rw [e,Prod.swap_swap])
  exact (card_le_card sub).trans card_le_two

/-- Cycle on unordered input representatives. Each *ordered* output value
has at most four preimages among ordered inputs. -/
theorem prepare [Fintype G] {A D M : Finset G} {r : ℕ} {p : Frame G}
    (nus : NoUniqueSums A) (st : Stage p A M D r) (ord : p.Orders M r) :
    ∃ T : Table G, T.D = D ∧ Accurate T p M (8*r) := by
  classical
  obtain ⟨f,good⟩ := stage_rows nus st ord
  let I := (D ×ˢ D).image canon
  obtain ⟨c,keep,inj,fixed⟩ := cycle_map I f
  let g := fun x => if c x = x then f x else c x
  have bound (s) (hs : s ∈ I) :
      g s ∈ D ×ˢ D ∧ ¬SamePair s.1 s.2 (g s).1 (g s).2 ∧
      p.Cheap M (8*r) (s.1+s.2-((g s).1+(g s).2)) := by
    obtain ⟨mem,eq⟩ := canon_ok s hs
    obtain ⟨ho,hd,err⟩ := good s.1 (mem_product.mp mem).1 s.2 (mem_product.mp mem).2
    by_cases h : c s = s
    · rw [show g s=f s by simp [g,h]]
      exact ⟨ho,hd,err.incl Subset.rfl (by omega)⟩
    rw [show g s=c s by simp [g,h]]
    obtain ⟨child,same⟩ := keep s hs
    obtain ⟨inD,eq'⟩ := canon_ok (c s) child
    have err' := (good _ (mem_product.mp inD).1 _ (mem_product.mp inD).2).2.2
    change p.Cheap M (4*r) ((c s).1+(c s).2-((f (c s)).1+(f (c s)).2)) at err'
    change p.Cheap M (4*r) (s.1+s.2-((f s).1+(f s).2)) at err
    rw [same] at err'
    refine ⟨inD,fun he => h (eq'.symm.trans ((canon_same (s:=s) (t:=c s) he).symm.trans eq)),?_⟩
    have delta := err.sub err'
    rw [sub_sub_sub_cancel_right] at delta
    exact delta.incl Subset.rfl (by omega)
  have few (x : G × G) : (I.filter (fun t => g t = x)).card ≤ 2 := by
    let P := I.filter (fun y => c y = y ∧ f y=x)
    let Q := I.filter (fun y => c y = x)
    have le₁ : P.card ≤ 1 := by
      rw [card_le_one]
      intro i hi j hj
      obtain ⟨a,b,d⟩ := mem_filter.mp hi
      obtain ⟨e,_,h⟩ := mem_filter.mp hj
      exact (fixed i a b j e (h.trans d.symm)).symm
    have le₂ : Q.card ≤ 1 := by
      rw [card_le_one]
      intro i hi j hj
      obtain ⟨a,b⟩ := mem_filter.mp hi
      obtain ⟨d,e⟩ := mem_filter.mp hj
      exact inj a d (b.trans e.symm)
    have sub : I.filter (fun t => g t = x) ⊆ P ∪ Q := by
      intro t ht
      obtain ⟨a,b⟩ := mem_filter.mp ht
      unfold g at b
      split at b
      · exact mem_union_left _ (mem_filter.mpr ⟨a,by assumption,b⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨a,b⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (by omega))
  let F := fun x y => g (canon (x,y))
  have mem (x) (hx : x ∈ D) (y) (hy : y ∈ D) : canon (x,y) ∈ I :=
    mem_image_of_mem _ (mem_product.mpr ⟨hx,hy⟩)
  have ne (x) (hx : x ∈ D) (y) (hy : y ∈ D) : ¬SamePair x y (F x y).1 (F x y).2 := by
    intro h
    apply (bound _ (mem x hx y hy)).2.1
    apply samePair_trans _ h
    rcases canon_cases (x,y) with c|c <;> rw [c]
    · exact samePair_refl _ _
    · exact Or.inr ⟨rfl,rfl⟩
  have capacity (u v : G) :
      ((D ×ˢ D).filter (fun t => F t.1 t.2=(u,v))).card ≤ 4 := by
    let Y := I.filter (fun t => g t=(u,v))
    let Z := (D ×ˢ D).filter (fun t => F t.1 t.2=(u,v))
    have incl : ∀ t ∈ Z, canon t ∈ Y := by
      intro t ht
      obtain ⟨a,b⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_image_of_mem _ a,b⟩
    exact (card_le_mul_card_image_of_maps_to incl 2
      (fun y _ => canon_cap Z y)).trans (Nat.mul_le_mul_left _ (few (u,v)))
  refine ⟨⟨D,F,fun x y => congrArg g (canon_swap x y),
      fun x hx y hy => (bound _ (mem x hx y hy)).1,ne,capacity⟩,rfl,?_⟩
  intro x hx y hy
  have h := (bound _ (mem x hx y hy)).2.2
  change p.Cheap M (8*r) (x+y-((g (canon (x,y))).1+(g (canon (x,y))).2))
  have e : (canon (x,y)).1+(canon (x,y)).2=x+y := by
    rcases canon_cases (x,y) with e|e <;> rw [e]
    exact add_comm _ _
  rwa [e] at h

end Tab
#print axioms Tab.prepare

namespace Tab
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

noncomputable def touched (p : Frame G) (M D N : Finset G) (r : ℕ) :=
  D.filter (fun i => ∃ v ∈ D, v ≠ i ∧ p.Cheap (M ∪ N) (10*r) (i-v))

structure Saturated (p : Frame G) (M D N : Finset G) (r L : ℕ) : Prop where
  cost : L*N.card ≤ (touched p M D N r).card
  best : ∀ B, L*B.card ≤ (touched p M D B r).card →
      (touched p M D B r).card ≤ (touched p M D N r).card

theorem saturate [Fintype G] (p : Frame G) (M D : Finset G) (r L : ℕ) :
    ∃ N, Saturated p M D N r L := by
  classical
  let c := fun B => (touched p M D B r).card
  let F := (univ : Finset (Finset G)).filter (fun B => L*B.card ≤ c B)
  have h : ∅ ∈ F := by simp [F]
  obtain ⟨N,hn,max⟩ := F.exists_max_image c ⟨_,h⟩
  exact ⟨N,(mem_filter.mp hn).2,fun B e => max B (mem_filter.mpr ⟨mem_univ _,e⟩)⟩

variable {p : Frame G} {A M D N : Finset G} {r L : ℕ}

theorem Saturated.noGain (h : Saturated p M D N r L)
    {J W : Finset G}
    (fresh : J ⊆ D \ touched p M D N r)
    (success : ∀ j ∈ J, ∃ v ∈ D, v ≠ j ∧ p.Cheap (M ∪ W) (10*r) (j-v)) :
    J.card ≤ L*W.card := by
  by_contra! many
  let T := touched p M D N r
  have sub : T ∪ J ⊆ touched p M D (N ∪ W) r := by
    intro x hx
    apply mem_filter.mpr
    rcases mem_union.mp hx with g|g
    · obtain ⟨inD,v,hv,ne,act⟩ := mem_filter.mp g
      exact ⟨inD,v,hv,ne,act.incl (union_subset_union Subset.rfl subset_union_left) le_rfl⟩
    obtain ⟨v,hv,ne,act⟩ := success x g
    exact ⟨(mem_sdiff.mp (fresh g)).1,v,hv,ne,
      act.incl (union_subset_union Subset.rfl subset_union_right) le_rfl⟩
  have dis : Disjoint T J := disjoint_left.mpr (fun _ hx hj => (mem_sdiff.mp (fresh hj)).2 hx)
  have c := card_le_card sub
  rw [card_union_of_disjoint dis] at c
  have a := Nat.mul_le_mul_left L (card_union_le N W)
  rw [mul_add] at a
  have k : L*N.card ≤ T.card := h.cost
  have max : (touched p M D (N ∪ W) r).card ≤ T.card := h.best _ (by omega)
  omega

/-- One simultaneous contraction, possibly using several types of rows. -/
theorem contract (st : Stage p A M D r) (N : Finset G) :
    ∃ D', Stage p A (M ∪ N) D' (32*r) ∧
        3*D'.card + (touched p M D N r).card ≤ 3*D.card := by
  let T := touched p M D N r
  have ok : ∀ i ∈ T, ∃ v ∈ D, v ≠ i ∧ p.Cheap (M ∪ N) (10*r) (i-v) :=
    fun _ h => (mem_filter.mp h).2
  choose! f hd ne he using ok
  obtain ⟨S,sub,size,safe⟩ := Greedy.remove_many T f
  have su : S ⊆ D := sub.trans (filter_subset _ _)
  have c := card_sdiff_add_card_eq_card su
  refine ⟨D \ S,⟨by have := st.pos;omega,?_,?_⟩,(by change 3*(_ : ℕ)+T.card ≤ _; omega)⟩
  · intro z hz
    obtain ⟨i,hi,cost⟩ := st.cover z hz
    by_cases inside : i ∈ S
    · have mem := sub inside
      refine ⟨f i,mem_sdiff.mpr ⟨hd _ mem,(safe _ inside).resolve_left
        (fun e => ne _ mem e)⟩,?_⟩
      rw [← sub_add_sub_cancel z i]
      exact ((cost.incl subset_union_left le_rfl).add (he _ mem)).incl Subset.rfl (by omega)
    exact ⟨i,mem_sdiff.mpr ⟨hi,inside⟩,cost.incl subset_union_left (by omega)⟩
  · intro x hx
    obtain ⟨z,hz,cost⟩ := st.supports x (mem_sdiff.mp hx).1
    exact ⟨z,hz,cost.incl subset_union_left (by omega)⟩

end Tab
#print axioms Tab.contract

namespace Tab
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace Table
variable (T : Table G)

def row (i j u v : G) : Prop := T.f i j = (u,v) ∨ T.f i j = (v,u)
def has (i j u : G) : Prop := (T.f i j).1=u ∨ (T.f i j).2=u
noncomputable def col (I : Finset G) (i u : G) := I.filter fun j => T.has i j u

theorem row.out {T : Table G} {i j u v : G} (h : T.row i j u v)
    (hi : i ∈ T.D) (hj : j ∈ T.D) : u ∈ T.D ∧ v ∈ T.D := by
  have a := T.output _ hi _ hj
  rcases h with e|e <;> rw [e] at a
  · exact mem_product.mp a
  exact (mem_product.mp a).symm

theorem row.rev {T : Table G} {i j u v : G} (h : T.row i j u v) : T.row j i u v := by
  unfold row
  rw [T.sym j i]
  exact h
theorem row.flip {T : Table G} {i j u v : G} (h : T.row i j u v) : T.row i j v u := h.symm
theorem row.mem {T : Table G} {i j u v : G} (h : T.row i j u v) : T.has i j u := by
  unfold has
  rcases h with e|e <;> simp [e]
theorem has.other {T : Table G} {i j u : G} (h : T.has i j u) : ∃ v, T.row i j u v := by
  rcases h with rfl|rfl
  · exact ⟨_,Or.inl (Prod.eta _).symm⟩
  exact ⟨_,Or.inr (Prod.eta _).symm⟩

theorem row.cost {T : Table G} {p : Frame G} {M : Finset G} {r : ℕ}
    {i j u v : G} (h : T.row i j u v)
    (valid : Accurate T p M r) (hi : i ∈ T.D) (hj : j ∈ T.D) :
    p.Cheap M r (i+j-(u+v)) := by
  have a := valid _ hi _ hj
  rcases h with e|e <;> rw [e] at a
  · exact a
  rw [add_comm u v]; exact a

theorem out_cap (u v : G) :
    ((T.D ×ˢ T.D).filter fun b => T.row b.1 b.2 u v).card ≤ 8 := by
  let R := T.D ×ˢ T.D
  have sub : (R.filter fun b => T.row b.1 b.2 u v) ⊆
      R.filter (fun b => T.f b.1 b.2 = (u,v)) ∪ R.filter (fun b => T.f b.1 b.2 = (v,u)) := by
    intro b hb
    obtain ⟨mem,e|e⟩ := mem_filter.mp hb
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,e⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem,e⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (T.capacity _ _) (T.capacity _ _)))

theorem incidence_cap (u : G) :
    ((T.D ×ˢ T.D).filter fun b => T.has b.1 b.2 u).card ≤ T.D.card*8 := by
  let g := fun v => (T.D ×ˢ T.D).filter (fun b => T.row b.1 b.2 u v)
  apply le_trans _ (card_biUnion_le_card_mul T.D g 8 (fun _ _ => T.out_cap _ _))
  apply card_le_card
  rintro ⟨i,j⟩ h
  obtain ⟨mem,hit⟩ := mem_filter.mp h
  obtain ⟨v,e⟩ := hit.other
  exact mem_biUnion.mpr ⟨v,(e.out (mem_product.mp mem).1 (mem_product.mp mem).2).2,
    mem_filter.mpr ⟨mem,e⟩⟩

theorem cap_col {p : Frame G} {M N : Finset G} {r L : ℕ}
    (valid : Accurate T p M (8*r)) (sat : Saturated p M T.D N r L)
    (pos : 1 ≤ r) (i : G) (hi : i ∈ T.D \ touched p M T.D N r)
    (u : G) : (T.col (T.D \ touched p M T.D N r) i u).card ≤ 2*L := by
  let I := T.D \ touched p M T.D N r
  have sub : I ⊆ T.D := sdiff_subset
  let W : Finset G := {i,u}
  have action : ∀ j ∈ T.col I i u, ∃ v ∈ T.D, v ≠ j ∧
      p.Cheap (M ∪ W) (10*r) (j-v) := by
    intro j hj
    obtain ⟨mem,hit⟩ := mem_filter.mp hj
    obtain ⟨v,row⟩ := hit.other
    have eq := row.cost valid (sub hi) (sub mem)
    have ne : v ≠ j := by
      rintro rfl
      have cost : p.Cheap M (8*r) (i-u) := by rwa [add_sub_add_right_eq_sub] at eq
      have diff : u ≠ i := by
        rintro rfl
        have dis := T.different _ (sub hi) _ (sub mem)
        rcases row with l|l <;> rw [l] at dis
        · exact dis (Or.inl ⟨rfl,rfl⟩)
        exact dis (Or.inr ⟨rfl,rfl⟩)
      exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨sub hi,u,
        (row.out (sub hi) (sub mem)).1,diff,cost.incl subset_union_left (by omega)⟩)
    refine ⟨v,(row.out (sub hi) (sub mem)).2,ne,?_⟩
    have a := p.mark (mem_union_right M (show i ∈ W by simp [W]))
    have b := p.mark (mem_union_right M (show u ∈ W by simp [W]))
    rw [show j-v = i+j-(u+v)+(u-i) by abel]
    exact ((eq.incl subset_union_left le_rfl).add (b.sub a)).incl Subset.rfl (by omega)
  exact (sat.noGain (filter_subset _ _) action).trans
    ((Nat.mul_le_mul_left L card_le_two).trans_eq (mul_comm _ _))

end Table
end Tab
#print axioms Tab.Table.cap_col

end Green27.Sparse

end

/- 35. Green27.TableReach -/
section

namespace Green27.Sparse
open Finset

namespace Tab
open scoped Classical
variable {G : Type*} [DecidableEq G]

/-- Grow any integer-valued score, with no division and no rounding loss. -/
theorem boost (D : Finset G) (ne : D.Nonempty) (score : Finset G → ℕ)
    (c gain : ℕ) (n : ℕ)
    (grow : ∀ Y ⊆ D, Y.card ≤ n →
      D.card*(c*score Y)+gain ≤ ∑ u ∈ D, c*score (insert u Y)) :
    ∃ Y ⊆ D, Y.card ≤ n ∧ n*gain ≤ D.card*(c*score Y) := by
  induction n with
  | zero => exact ⟨∅,empty_subset _,by simp⟩
  | succ n ih =>
    obtain ⟨Y,sub,sz,amount⟩ := ih (fun Z zs zc => grow Z zs (by omega))
    obtain ⟨u,hu,top⟩ := D.exists_max_image (fun u => c*score (insert u Y)) ne
    have b := (grow Y sub (by omega)).trans (sum_le_card_nsmul D _ _ top)
    rw [smul_eq_mul] at b
    exact ⟨insert u Y,insert_subset hu sub,(card_insert_le _ _).trans (by omega),
      by rw [Nat.succ_mul]; omega⟩

theorem fibre_sum {I : Type*} (U : Finset I) (D : Finset G) (W : I → Finset G)
    (incl : ∀ i ∈ U, W i ⊆ D) :
    ∑ i ∈ U, (W i).card = ∑ z ∈ D, (U.filter fun i => z ∈ W i).card := by
  rw [← Greedy.double_count U D (fun i z => z ∈ W i)]
  apply sum_congr rfl
  intro i hi
  congr 1
  ext z
  rw [mem_filter]
  exact ⟨fun h => ⟨incl i hi h,h⟩,And.right⟩

theorem popular {I : Type*} (S : Finset I) (D : Finset G) (f : I → G)
    (mem : ∀ i ∈ S, f i ∈ D) {l b : ℕ} (pos : 0 < l) (size : D.card ≤ l*b) :
    ∃ Y ⊆ D, Y.card ≤ l ∧ S.card ≤ (2*b+2)*(S.filter fun i => f i ∈ Y).card := by
  classical
  by_cases ne : S.Nonempty
  · obtain ⟨i,hi⟩ := ne
    have has : D.Nonempty := ⟨_,mem i hi⟩
    let score := fun Y : Finset G => (S.filter fun j => f j ∈ Y).card
    by_contra! bad
    have grow (Y) (sub : Y ⊆ D) (sz : Y.card ≤ l) :
        D.card*(2*score Y)+S.card ≤ ∑ u ∈ D, 2*score (insert u Y) := by
      let U := S.filter (fun j => f j ∉ Y)
      have eq : score Y + U.card = S.card := card_filter_add_card_filter_not _
      have big : S.card ≤ 2*U.card := by
        have h : (2*b+2)*score Y < S.card := bad Y sub sz
        nlinarith
      have step (u) (_ : u ∈ D) :
          2*score Y + 2*(U.filter fun j => f j=u).card ≤ 2*score (insert u Y) := by
        have inc : (S.filter fun j => f j ∈ Y) ∪ (U.filter fun j => f j=u)
            ⊆ (S.filter fun j => f j ∈ insert u Y) := by
          intro j hj
          rcases mem_union.mp hj with h|h
          · exact mem_filter.mpr ⟨(mem_filter.mp h).1,mem_insert_of_mem (mem_filter.mp h).2⟩
          exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,
            mem_insert.mpr (Or.inl (mem_filter.mp h).2)⟩
        have dis : Disjoint (S.filter fun j => f j ∈ Y) (U.filter fun j => f j=u) :=
          disjoint_left.mpr fun _ x y => (mem_filter.mp (mem_filter.mp y).1).2 (mem_filter.mp x).2
        have h := card_le_card inc
        rw [card_union_of_disjoint dis] at h
        rw [← mul_add]
        exact Nat.mul_le_mul_left _ h
      have est := sum_le_sum step
      have total := card_eq_sum_card_fiberwise (s:=U) (t:=D) (f:=f)
        (fun j h => mem j (mem_filter.mp h).1)
      rw [sum_add_distrib,sum_const,smul_eq_mul,←mul_sum,←total] at est
      omega
    obtain ⟨Y,sub,sz,h⟩ := boost D has score 2 S.card l grow
    have k : (2*b+2)*score Y < S.card := bad _ sub sz
    nlinarith only [Nat.mul_lt_mul_of_pos_left k pos,h,
      Nat.mul_le_mul_right (2*score Y) size,Nat.zero_le (l*score Y)]
  · exact ⟨∅,empty_subset _,by simp [not_nonempty_iff_eq_empty.mp ne]⟩

end Tab
#print axioms Tab.popular

namespace Tab.Table
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G] (T : Table G)

noncomputable def reach (J Y : Finset G) (i : G) :=
  (J.filter (fun j => (T.f i j).1 ∈ Y)).image fun j => (T.f i j).2

theorem increase {J Y Z : Finset G} {i} (sub : Y ⊆ Z) :
    T.reach J Y i ⊆ T.reach J Z i := by
  intro v hv
  obtain ⟨j,h,rfl⟩ := mem_image.mp hv
  exact mem_image.mpr ⟨j,mem_filter.mpr ⟨(mem_filter.mp h).1,sub (mem_filter.mp h).2⟩,rfl⟩

theorem reach_in {J : Finset G} (sub : J ⊆ T.D) (Y : Finset G)
    {i : G} (hi : i ∈ T.D) : T.reach J Y i ⊆ T.D := by
  intro v hv
  obtain ⟨j,h,rfl⟩ := mem_image.mp hv
  exact (mem_product.mp (T.output i hi _ (sub (mem_filter.mp h).1))).2

noncomputable def score (J Y : Finset G) (H : ℕ) (i : G) :=
  min H (T.reach J Y i).card

theorem gain_row {J : Finset G} (sub : J ⊆ T.D) (Y : Finset G)
    {i : G} (hi : i ∈ T.D) {L s : ℕ}
    (cap : ∀ u, (T.col J i u).card ≤ L) (lots : 2*s*L ≤ J.card)
    (sm : (T.reach J Y i).card < s) :
    T.D.card*(8*T.score J Y (s+L) i)+J.card ≤
      ∑ u ∈ T.D, 8*T.score J (insert u Y) (s+L) i := by
  let Z := T.reach J Y i
  let U := J.filter (fun j => (T.f i j).2 ∉ Z)
  have miss : J ⊆ U ∪ Z.biUnion (T.col J i) := by
    intro j hj
    by_cases e : (T.f i j).2 ∈ Z
    · exact mem_union_right _ (mem_biUnion.mpr ⟨_,e,mem_filter.mpr ⟨hj,Or.inr rfl⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hj,e⟩)
  have bound : J.card ≤ 2*U.card := by
    have w := (card_le_card miss).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_biUnion_le_card_mul Z _ L (fun u _ => cap u)) _))
    have h : Z.card ≤ s := sm.le
    nlinarith [Nat.mul_le_mul_right L h]
  let hits := fun u => U.filter (fun j => (T.f i j).1=u)
  have each (u) (_ : u ∈ T.D) :
      8*T.score J Y (s+L) i + 2*(hits u).card ≤ 8*T.score J (insert u Y) (s+L) i := by
    let f := fun j => (T.f i j).2
    have enum (v) (_ : v ∈ (hits u).image f) : ((hits u).filter (fun j => f j=v)).card ≤ 4 := by
      refine le_trans ?_ (T.capacity u v)
      apply card_le_card_of_injOn (fun j => (i,j))
      · intro j h
        obtain ⟨h',e⟩ := mem_filter.mp h
        obtain ⟨hj,e'⟩ := mem_filter.mp h'
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hi,sub (mem_filter.mp hj).1⟩,Prod.ext e' e⟩
      exact fun _ _ _ _ h => congrArg Prod.snd h
    have cnt := card_le_mul_card_image_of_maps_to
      (fun j hj => mem_image_of_mem f (show j ∈ hits u from hj)) 4 enum
    have inc : Z ∪ (hits u).image f ⊆ T.reach J (insert u Y) i := by
      intro v hv
      rcases mem_union.mp hv with v1|v2
      · exact T.increase (subset_insert u Y) v1
      obtain ⟨j,hj,rfl⟩ := mem_image.mp v2
      obtain ⟨hj',eq⟩ := mem_filter.mp hj
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨(mem_filter.mp hj').1,mem_insert.mpr (Or.inl eq)⟩,rfl⟩
    have dis : Disjoint Z ((hits u).image f) := by
      refine disjoint_left.mpr ?_
      intro v hv hv'
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv'
      exact (mem_filter.mp (mem_filter.mp hj).1).2 hv
    have extra := card_le_card inc
    rw [card_union_of_disjoint dis] at extra
    have low : (hits u).card ≤ L := by
      refine le_trans (card_le_card ?_) (cap u)
      intro j h
      obtain ⟨h',eq⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp h').1,Or.inl eq⟩
    change (T.reach J Y i).card + _ ≤ _ at extra
    unfold score
    omega
  have total : U.card = ∑ u ∈ T.D, (hits u).card :=
    card_eq_sum_card_fiberwise (s:=U) (t:=T.D) (f:=fun j => (T.f i j).1)
      (fun j h => (mem_product.mp (T.output i hi _ (sub (mem_filter.mp h).1))).1)
  have all := sum_le_sum each
  rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,←total] at all
  omega

end Tab.Table
#print axioms Tab.Table.gain_row

namespace Tab
variable {G : Type*} [DecidableEq G]
theorem budget_gain (D I : Finset G) (ne : D.Nonempty)
    (f : Finset G → G → ℕ) (loss : Finset G → Finset G)
    {a Z b c top : ℕ}
    (within : ∀ Y, loss Y ⊆ I) (upper : ∀ Y i, f Y i ≤ top)
    (inc : ∀ Y i x, f Y i ≤ f (insert x Y) i)
    (row : ∀ Y i, i ∈ loss Y → D.card*(c*f Y i)+b ≤ ∑ x ∈ D, c*f (insert x Y) i)
    (room : D.card*(c*(I.card*top)) < a*(Z*b)) :
    ∃ Y ⊆ D, Y.card ≤ a ∧ (loss Y).card ≤ Z := by
  by_contra! bad
  let score := fun Y => ∑ i ∈ I, f Y i
  have grow (Y) (hy : Y ⊆ D) (sz : Y.card ≤ a) :
      D.card*(c*score Y)+Z*b ≤ ∑ u ∈ D, c*score (insert u Y) := by
    have each (i) (_ : i ∈ I) :
        D.card*(c*f Y i)+(if i ∈ loss Y then b else 0) ≤ ∑ x ∈ D, c*f (insert x Y) i := by
      by_cases h : i ∈ loss Y
      · rw [if_pos h]; exact row _ _ h
      rw [if_neg h,add_zero]
      have hi := sum_le_sum (s:=D) (f:=fun _ => c*f Y i) (g:=fun x => c*f (insert x Y) i)
        (fun x _ => Nat.mul_le_mul_left c (inc Y i x))
      simpa using hi
    have e := sum_le_sum each
    have incl : I.filter (fun i => i ∈ loss Y) = loss Y := by
      ext i; rw [mem_filter]
      exact ⟨And.right, fun h => ⟨within _ h,h⟩⟩
    rw [sum_add_distrib,← sum_filter,incl,sum_const,smul_eq_mul,←mul_sum,←mul_sum,sum_comm] at e
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right b (bad _ hy sz).le) _).trans
      (e.trans (sum_le_sum (fun _ _ => by rw [mul_sum])))
  obtain ⟨Y,_,_,ach⟩ := boost D ne score c _ a grow
  have ub : score Y ≤ I.card*top := sum_le_card_nsmul _ _ _ (fun i _ => upper _ _)
  exact room.not_ge (ach.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ub)))

namespace Table
variable [AddCommGroup G] (T : Table G)
open scoped Classical

theorem catch_pairs {I J : Finset G} (sub : I ⊆ T.D) (ji : J ⊆ I)
    (nonempty : T.D.Nonempty) {L s a Z : ℕ}
    (cap : ∀ i ∈ I, ∀ u, (T.col J i u).card ≤ L)
    (lots : 2*s*L ≤ J.card)
    (room : T.D.card*(8*(I.card*(s+L))) < a*(Z*J.card))
    (room' : T.D.card*I.card < a*(Z*s)) :
    ∃ Y W : Finset G, Y.card ≤ a ∧ W.card ≤ a ∧
      ∃ U ⊆ I, U.card ≤ 2*Z ∧ ∀ i ∈ I, i ∉ U →
        ∃ j ∈ J, (T.f i j).1 ∈ Y ∧ (T.f i j).2 ∈ W := by
  let loss := fun Y => I.filter (fun i => (T.reach J Y i).card < s)
  obtain ⟨Y,_,sy,small⟩ := budget_gain T.D I nonempty (fun Y => T.score J Y (s+L))
    loss (fun _ => filter_subset _ _) (fun _ _ => min_le_left _ _)
    (fun Y i u => min_le_min le_rfl (card_le_card (T.increase (J:=J) (i:=i) (subset_insert u Y))))
    (fun Y i h => T.gain_row (ji.trans sub) Y (sub (mem_filter.mp h).1)
      (cap i (mem_filter.mp h).1) lots (mem_filter.mp h).2) room
  let I' := I \ loss Y
  let hit := fun (W : Finset G) (i : G) =>
    if Disjoint (T.reach J Y i) W then (0:ℕ) else 1
  let miss := fun W => I'.filter (fun i => Disjoint (T.reach J Y i) W)
  have monotone (W : Finset G) (i u : G) : hit W i ≤ hit (insert u W) i := by
    unfold hit
    split
    · exact Nat.zero_le _
    next h =>
      rw [if_neg (fun e => h (Disjoint.mono_right (subset_insert _ _) e))]
  have row (W) (i) (h : i ∈ miss W) :
      T.D.card*(1*hit W i)+s ≤ ∑ u ∈ T.D, 1*hit (insert u W) i := by
    obtain ⟨hi,dis⟩ := mem_filter.mp h
    obtain ⟨hi',rich⟩ := mem_sdiff.mp hi
    have count : s ≤ (T.reach J Y i).card :=
      le_of_not_gt (fun small => rich (mem_filter.mpr ⟨hi',small⟩))
    have incl : T.reach J Y i ⊆ T.D := T.reach_in (ji.trans sub) _ (sub hi')
    have sum := sum_le_sum (s:=T.D)
      (f:=fun u => if u ∈ T.reach J Y i then 1 else 0)
      (g:=fun u => 1*hit (insert u W) i)
      (fun u _ => by
        by_cases e : u ∈ T.reach J Y i
        · have h' : ¬Disjoint (T.reach J Y i) (insert u W) :=
            not_disjoint_iff.mpr ⟨u,e,mem_insert_self _ _⟩
          simp [e,hit,h']
        · simp [e])
    have f : T.D.filter (fun u => u ∈ T.reach J Y i) = T.reach J Y i := by
      ext u; rw [mem_filter]
      exact ⟨And.right,fun e => ⟨incl e,e⟩⟩
    rw [← Greedy.cardif,f] at sum
    simpa [hit,dis] using count.trans sum
  have b : T.D.card * (1*(I'.card*1)) < a*(Z*s) := by
    rw [one_mul,mul_one]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card sdiff_subset)) room'
  obtain ⟨W,_,sw,small'⟩ := budget_gain T.D I' nonempty hit miss
    (fun _ => filter_subset _ _) (fun _ _ => by unfold hit; split <;> omega)
    monotone row b
  refine ⟨Y,W,sy,sw,loss Y ∪ miss W,union_subset (filter_subset _ _)
    ((filter_subset _ _).trans sdiff_subset),(card_union_le _ _).trans (by omega),?_⟩
  intro i hi out
  rw [mem_union,not_or] at out
  have g : ¬Disjoint (T.reach J Y i) W :=
    fun e => out.2 (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi,out.1⟩,e⟩)
  obtain ⟨v,hv,hW⟩ := not_disjoint_iff.mp g
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  exact ⟨j,(mem_filter.mp hj).1,(mem_filter.mp hj).2,hW⟩
end Table
end Tab
#print axioms Tab.Table.catch_pairs

end Green27.Sparse

end

/- 36. Green27.TableConflict -/
section

namespace Green27.Sparse
open Finset

open scoped Classical
namespace Tab
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

namespace Table
variable (T : Table G)
noncomputable def hot (I : Finset G) (l : ℕ) (i u : G) := l ≤ (T.col I i u).card
noncomputable def outgoing (I : Finset G) (l : ℕ) (i : G) :=
  I.filter (fun u => T.hot I l i u)
noncomputable def incoming (I : Finset G) (l : ℕ) (u : G) :=
  I.filter (fun i => T.hot I l i u)
noncomputable def conflicts₁ (I : Finset G) (l : ℕ) (i : G) :=
  I.filter fun j => (T.f i j).1 ∈ T.outgoing I l i ∧ (T.f i j).2 ∈ T.outgoing I l i
noncomputable def conflicts₂ (I : Finset G) (l : ℕ) (u : G) :=
  I.filter fun v => ∃ i ∈ T.incoming I l u, ∃ j ∈ T.incoming I l u, T.row i j u v

theorem out_size (I : Finset G) (l : ℕ) (i : G) :
    (T.outgoing I l i).card*l ≤ I.card*2 := by
  let U := T.outgoing I l i
  have total : U.card*l ≤ ∑ u ∈ U, (T.col I i u).card := by
    have h := sum_le_sum (s:=U) (f:=fun _ => l)
      (g:=fun u => (T.col I i u).card) (fun u hu => (mem_filter.mp hu).2)
    simpa using h
  unfold col at total
  rw [Greedy.double_count U I (fun u j => T.has i j u)] at total
  apply total.trans
  apply le_trans (sum_le_card_nsmul I _ 2 _)
  · exact le_rfl
  intro j _
  have sub : U.filter (fun u => T.has i j u) ⊆ {(T.f i j).1,(T.f i j).2} := by
    intro a ha
    rw [mem_insert,mem_singleton]
    exact (mem_filter.mp ha).2.imp Eq.symm Eq.symm
  exact (card_le_card sub).trans card_le_two

theorem in_size {I : Finset G} (sub : I ⊆ T.D) (l : ℕ) (u : G) :
    (T.incoming I l u).card*l ≤ T.D.card*8 := by
  let U := T.incoming I l u
  let B := fun i => ({i} : Finset G) ×ˢ T.col I i u
  have dis : Set.PairwiseDisjoint (U : Set G) B := by
    intro x _ y _ ne
    exact disjoint_left.mpr fun _ h k =>
      ne ((mem_singleton.mp (mem_product.mp h).1).symm.trans (mem_singleton.mp (mem_product.mp k).1))
  have incl : U.biUnion B ⊆ (T.D ×ˢ T.D).filter fun z => T.has z.1 z.2 u := by
    rintro ⟨i,j⟩ h
    obtain ⟨x,hx,h⟩ := mem_biUnion.mp h
    obtain ⟨e,g⟩ := mem_product.mp h
    have eq : i=x := mem_singleton.mp e
    subst i
    obtain ⟨hj,h'⟩ := mem_filter.mp g
    exact mem_filter.mpr ⟨mem_product.mpr ⟨sub (mem_filter.mp hx).1,sub hj⟩,h'⟩
  have h := (card_le_card incl).trans (T.incidence_cap u)
  rw [card_biUnion dis] at h
  refine le_trans ?_ h
  have e := sum_le_sum (s:=U) (f:=fun _ => l) (g:=fun i => (B i).card) (fun i hi => by
    have p : l ≤ (T.col I i u).card := (mem_filter.mp hi).2
    simpa [B] using p)
  simpa using e

/-- The same input to the small-alphabet argument covers collisions
from either side of the table. -/
def ChartWitness (p : Frame G) (M I : Finset G) (r l b : ℕ) : Prop :=
  ∃ z : G, ∃ J ⊆ I, ∃ C : Finset G, b ≤ J.card ∧ C.card*l ≤ T.D.card*8 ∧
    ∀ j ∈ J, ∃ x ∈ C, ∃ y ∈ C, p.Cheap M (8*r) (j+z-(x+y))

theorem classify {p : Frame G} {M I : Finset G} {r : ℕ}
    (valid : Accurate T p M (8*r)) (incl : I ⊆ T.D) (l b : ℕ)
    (no : ¬ T.ChartWitness p M I r l b) (z : G) (hz : z ∈ I) :
    (T.conflicts₁ I l z).card < b ∧ (T.conflicts₂ I l z).card < b := by
  constructor
  · by_contra! many
    refine no ⟨z,T.conflicts₁ I l z,filter_subset _ _,T.outgoing I l z,many,
      (T.out_size I l z).trans (Nat.mul_le_mul (card_le_card incl) (by decide)),?_⟩
    intro j hj
    obtain ⟨jI,hx,hy⟩ := mem_filter.mp hj
    exact ⟨_,hx,_,hy,by rw [add_comm j z]; exact valid _ (incl hz) _ (incl jI)⟩
  · by_contra! many
    refine no ⟨z,T.conflicts₂ I l z,filter_subset _ _,T.incoming I l z,many,
      T.in_size incl l z,?_⟩
    intro j hj
    obtain ⟨_,x,hx,y,hy,row⟩ := mem_filter.mp hj
    have w := row.cost valid (incl (mem_filter.mp hx).1) (incl (mem_filter.mp hy).1)
    refine ⟨x,hx,y,hy,?_⟩
    rw [add_comm j z, ←neg_sub]
    exact w.neg

end Table
end Tab
#print axioms Tab.Table.classify

namespace Tab
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {p : Frame G} {A M I N : Finset G} {r l b L : ℕ} {T : Table G}

theorem Table.ChartWitness.supply (w : T.ChartWitness p M I r l b)
    {s d : ℕ} (sp : 0 < s) (lp : 0 < l) (pos : 1 ≤ r)
    (cap : T.D.card*8 ≤ s*d*l) :
    ∃ P J : Finset G, P.card ≤ 2*s+1 ∧ J ⊆ I ∧ b ≤ (2*d+2)^2*J.card ∧
      ∀ j ∈ J, p.Cheap (M ∪ P) (11*r) j := by
  classical
  obtain ⟨z,U,sub,C,low,bound,each⟩ := w
  have small := Nat.le_of_mul_le_mul_right (bound.trans cap) lp
  choose! x hx y hy he using each
  obtain ⟨Y,_,sy,a⟩ := popular U C x hx sp small
  let V := U.filter fun j => x j ∈ Y
  obtain ⟨W,_,sw,c⟩ := popular V C y (fun i hi => hy i (mem_filter.mp hi).1) sp small
  let J := V.filter fun j => y j ∈ W
  let P := insert z (Y ∪ W)
  have bill : P.card ≤ 2*s+1 := (card_insert_le _ _).trans
    (by have := card_union_le Y W; omega)
  refine ⟨P,J,bill,(filter_subset _ _).trans ((filter_subset _ _).trans sub),
    low.trans (a.trans ?_),?_⟩
  · rw [sq,mul_assoc]
    exact Nat.mul_le_mul_left _ c
  intro j hj
  obtain ⟨hv,hw⟩ := mem_filter.mp hj
  obtain ⟨hu,hy'⟩ := mem_filter.mp hv
  have X := p.mark (mem_union_right M (show x j ∈ P from
    mem_insert_of_mem (mem_union_left _ hy')))
  have Y' := p.mark (mem_union_right M (show y j ∈ P from
    mem_insert_of_mem (mem_union_right _ hw)))
  have Z := p.mark (mem_union_right M (show z ∈ P from mem_insert_self _ _))
  have fine := ((he j hu).incl subset_union_left le_rfl).add ((X.add Y').sub Z)
  exact (show p.Cheap (M ∪ P) (8*r+(1+1+1)) j from by
    convert fine using 1;abel).incl Subset.rfl (by omega)

structure Deal (m l b L s d a Z width : ℕ) : Prop where
  sp : 0 < s
  lp : 0 < l
  flat : m*8 ≤ s*d*l
  first : (2*d+2)^2*(2*width*(2*L)) ≤ b
  mass : (2*d+2)^2*(m*(8*(m*(width+2*L)))) < a*(Z*b)
  last : m*m < a*(Z*width)

theorem chart_reduction
    (nus : NoUniqueSums A) (st : Stage p A M T.D r) (valid : Accurate T p M (8*r))
    (sat : Saturated p M T.D N r L)
    (eq : I = T.D \ touched p M T.D N r)
    (w : T.ChartWitness p M I r l b) {s d a Z width : ℕ}
    (deal : Deal T.D.card l b L s d a Z width) :
    ∃ P C R : Finset G, P.card ≤ 2*s+1 ∧ C.card ≤ 2*a ∧
      R.card ≤ (touched p M T.D N r).card+2*Z ∧
      ∀ z ∈ A, p.Given C (M ∪ P) (20*r) z ∨ ∃ x ∈ R, p.Cheap (M ∪ P) (20*r) (z-x) := by
  subst I
  let I := T.D \ touched p M T.D N r
  have sub : I ⊆ T.D := sdiff_subset
  have ne : T.D.Nonempty := by
    obtain ⟨z,hz⟩ := nus_nonempty nus
    obtain ⟨x,hx,_⟩ := st.cover _ hz
    exact ⟨x,hx⟩
  obtain ⟨P,J,cost,ji,big,cheap⟩ := w.supply deal.sp deal.lp st.pos deal.flat
  have cap (i) (hi : i ∈ I) (u : G) : (T.col J i u).card ≤ 2*L := by
    refine le_trans (card_le_card ?_) (T.cap_col valid sat st.pos i hi u)
    exact filter_subset_filter _ ji
  have lots : 2*width*(2*L) ≤ J.card :=
    Nat.le_of_mul_le_mul_left (deal.first.trans big) (by positivity)
  have bound : T.D.card*(8*(I.card*(width+2*L))) < a*(Z*J.card) := by
    have pos : 0 < (2*d+2)^2 := by positivity
    have shrink := Nat.mul_le_mul_left T.D.card
      (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right (width+2*L) (card_le_card sub)))
    have goal := (Nat.mul_le_mul_left _ shrink).trans_lt deal.mass
    have ub := Nat.mul_le_mul_left a (Nat.mul_le_mul_left Z big)
    exact Nat.lt_of_mul_lt_mul_left (goal.trans_le (ub.trans_eq (by ring)))
  obtain ⟨Y,W,sy,sw,U,_,su,all⟩ := T.catch_pairs sub ji ne cap lots bound
    ((Nat.mul_le_mul_left _ (card_le_card sub)).trans_lt deal.last)
  refine ⟨P,Y ∪ W,touched p M T.D N r ∪ U,cost,(card_union_le Y W).trans (by omega),
    (card_union_le _ _).trans (by omega),?_⟩
  intro z hz
  obtain ⟨i,hi,offset⟩ := st.cover z hz
  by_cases bad : i ∈ touched p M T.D N r ∪ U
  · exact Or.inr ⟨i,bad,offset.incl subset_union_left (by omega)⟩
  rw [mem_union,not_or] at bad
  obtain ⟨j,hj,hY,hW⟩ := all i (mem_sdiff.mpr ⟨hi,bad.1⟩) bad.2
  have full := ((offset.incl (show M ⊆ M ∪ P from subset_union_left) le_rfl).add
    ((valid i hi j (sub (ji hj))).incl subset_union_left le_rfl)).sub (cheap j hj)
  refine Or.inl ⟨_,mem_union_left _ hY,_,mem_union_right _ hW,?_⟩
  convert full.incl Subset.rfl (show r + 8*r+11*r ≤ 20*r by omega) using 1
  abel

end Tab
#print axioms Tab.chart_reduction

end Green27.Sparse

end

/- 37. Green27.TablePool -/
section

namespace Green27.Sparse
open Finset

namespace Tab
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
open scoped Classical

def OK (I : Finset G) (f : G → Finset G) (x y : G) : Prop :=
  x ∈ I ∧ y ∈ I ∧ x ≠ y ∧ y ∉ f x ∧ x ∉ f y

theorem OK.sym {I : Finset G} {f : G → Finset G} {x y : G} (h : OK I f x y) :
    OK I f y x := ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.2,h.2.2.2.1⟩

theorem loss_bound (D I : Finset G) (sub : I ⊆ D) (f : G → Finset G)
    {b : ℕ} (cap : ∀ x ∈ I, (f x).card < b) :
    ((D ×ˢ D).filter (fun z => ¬OK I f z.1 z.2)).card ≤
       2*(D.card*(D \ I).card + D.card + D.card*b) := by
  let B := ((D \ I) ×ˢ D) ∪ (D.image fun x => (x,x)) ∪
      (I.biUnion fun x => ({x}:Finset G) ×ˢ f x)
  have size : B.card ≤ D.card*(D \ I).card + D.card + D.card*b := by
    have hit : (I.biUnion fun x => ({x}:Finset G) ×ˢ f x).card ≤ D.card*b :=
      (card_biUnion_le_card_mul I _ b (fun x h => by simpa using (cap x h).le)).trans
        (Nat.mul_le_mul_right _ (card_le_card sub))
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ hit)
    exact (card_union_le _ _).trans (Nat.add_le_add
      (by rw [card_product,Nat.mul_comm]) card_image_le)
  have present (x y : G) (hx : x ∈ D) (hy : y ∈ D) (e : (x,y) ∉ B) :
      x ∈ I ∧ x ≠ y ∧ y ∉ f x := by
    have mem : x ∈ I := by
      by_contra n
      exact e (mem_union_left _ (mem_union_left _
        (mem_product.mpr ⟨mem_sdiff.mpr ⟨hx,n⟩,hy⟩)))
    refine ⟨mem,?_,?_⟩
    · rintro rfl
      exact e (mem_union_left _ (mem_union_right _ (mem_image_of_mem (fun x => (x,x)) hx)))
    · intro c
      exact e (mem_union_right _ (mem_biUnion.mpr ⟨x,mem,mem_product.mpr
        ⟨mem_singleton_self _,c⟩⟩))
  have incl : (D ×ˢ D).filter (fun z => ¬OK I f z.1 z.2) ⊆ B ∪ B.image Prod.swap := by
    rintro ⟨x,y⟩ h
    obtain ⟨hd,bad⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hd
    by_cases xy : (x,y) ∈ B
    · exact mem_union_left _ xy
    by_cases yx : (y,x) ∈ B
    · exact mem_union_right _ (mem_image.mpr ⟨(y,x),yx,rfl⟩)
    obtain ⟨i,j,k⟩ := present _ _ hx hy xy
    obtain ⟨u,_,v⟩ := present _ _ hy hx yx
    exact (bad ⟨i,u,j,k,v⟩).elim
  rw [two_mul]
  exact (card_le_card incl).trans ((card_union_le _ _).trans
    (Nat.add_le_add size (card_image_le.trans size)))

namespace Table
variable (T : Table G)
noncomputable def pool (I : Finset G) (l : ℕ) :=
  (T.D ×ˢ T.D).filter fun z => OK I (T.conflicts₁ I l) z.1 z.2 ∧
    OK I (T.conflicts₂ I l) (T.f z.1 z.2).1 (T.f z.1 z.2).2

theorem pool_loss {p : Frame G} {I M : Finset G} {r l b : ℕ}
    (valid : Accurate T p M (8*r)) (incl : I ⊆ T.D)
    (no : ¬T.ChartWitness p M I r l b) :
    ((T.D ×ˢ T.D) \ T.pool I l).card ≤
    10*(T.D.card*(T.D \ I).card + T.D.card + T.D.card*b) := by
  let B := (T.D ×ˢ T.D).filter (fun z => ¬OK I (T.conflicts₁ I l) z.1 z.2)
  let C := (T.D ×ˢ T.D).filter (fun z => ¬OK I (T.conflicts₂ I l) z.1 z.2)
  let g := fun z : G × G => T.f z.1 z.2
  let U := (T.D ×ˢ T.D).filter (fun z => g z ∈ C)
  have bound : U.card ≤ 4*C.card := by
    apply card_le_mul_card_image_of_maps_to (f:=g) (fun _ h => (mem_filter.mp h).2)
    intro y _
    refine le_trans (card_le_card ?_) (T.capacity y.1 y.2)
    exact filter_subset_filter _ (filter_subset _ _)
  have sub : (T.D ×ˢ T.D) \ T.pool I l ⊆ B ∪ U := by
    intro z hz
    obtain ⟨mem,miss⟩ := mem_sdiff.mp hz
    by_cases h : OK I (T.conflicts₁ I l) z.1 z.2
    · have out : g z ∈ T.D ×ˢ T.D :=
        T.output _ (mem_product.mp mem).1 _ (mem_product.mp mem).2
      exact mem_union_right _ (mem_filter.mpr ⟨mem,mem_filter.mpr
        ⟨out,fun e => miss (mem_filter.mpr ⟨mem,h,e⟩)⟩⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem,h⟩)
  have a := (card_le_card sub).trans (card_union_le _ _)
  have h := T.classify valid incl l b no
  have hb := loss_bound T.D I incl (T.conflicts₁ I l) (fun x h' => (h _ h').1)
  have hc := loss_bound T.D I incl (T.conflicts₂ I l) (fun x h' => (h _ h').2)
  unfold B C at *
  omega

variable {T : Table G} {I M N : Finset G} {p : Frame G} {r l : ℕ}
theorem members {i j : G} (h : (i,j) ∈ T.pool I l) :
    i ∈ I ∧ j ∈ I ∧ i ≠ j ∧ (T.f i j).1 ∈ I ∧ (T.f i j).2 ∈ I ∧ (T.f i j).1 ≠ (T.f i j).2 := by
  obtain ⟨_,a,b⟩ := mem_filter.mp h
  exact ⟨a.1,a.2.1,a.2.2.1,b.1,b.2.1,b.2.2.1⟩

theorem pool_rev {i j : G} (h : (i,j) ∈ T.pool I l) : (j,i) ∈ T.pool I l := by
  obtain ⟨m,a,b⟩ := mem_filter.mp h
  have h' : OK I (T.conflicts₂ I l) (T.f j i).1 (T.f j i).2 := by rw [T.sym j i]; exact b
  exact mem_filter.mpr ⟨mem_product.mpr (mem_product.mp m).symm,a.sym,h'⟩

theorem no_double_out {i j u v : G} (h : (i,j) ∈ T.pool I l)
    (row : T.row i j u v) (a : T.hot I l i u) (b : T.hot I l i v) : False := by
  obtain ⟨_,hj,_,hu,hv,_⟩ := members h
  apply (mem_filter.mp h).2.1.2.2.2.1
  apply mem_filter.mpr
  refine ⟨hj,?_⟩
  change (T.f i j).1 ∈ T.outgoing I l i ∧ (T.f i j).2 ∈ T.outgoing I l i
  rcases row with e|e
  · exact ⟨mem_filter.mpr ⟨hu,by rwa [e]⟩,mem_filter.mpr ⟨hv,by rwa [e]⟩⟩
  · exact ⟨mem_filter.mpr ⟨hu,by rwa [e]⟩,mem_filter.mpr ⟨hv,by rwa [e]⟩⟩

theorem no_double_in {i j u v : G} (h : (i,j) ∈ T.pool I l)
    (row : T.row i j u v) (a : T.hot I l i u) (b : T.hot I l j u) : False := by
  obtain ⟨hi,hj,_,hu,hv,_⟩ := members h
  have ok := (mem_filter.mp h).2.2
  change OK I (T.conflicts₂ I l) (T.f i j).1 (T.f i j).2 at ok
  have ban : v ∉ T.conflicts₂ I l u := by
    rcases row with e|e <;> rw [e] at ok
    · exact ok.2.2.2.1
    · exact ok.2.2.2.2
  apply ban
  have mem : v ∈ I := by
    rcases row with e|e
    · rw [e] at hv; exact hv
    · rw [e] at hu; exact hu
  exact mem_filter.mpr ⟨mem,i,mem_filter.mpr ⟨hi,a⟩,j,mem_filter.mpr ⟨hj,b⟩,row⟩
end Table
end Tab
#print axioms Tab.Table.pool_loss
#print axioms Tab.Table.no_double_out
#print axioms Tab.Table.no_double_in

namespace Tab.Table
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable (T : Table G) (I : Finset G) (l : ℕ)

noncomputable def branch (Y W : Finset G) (j : G) :=
  (Y ×ˢ W).filter (fun p => (p.1,j) ∈ T.pool I l ∧ T.has p.1 j p.2 ∧ T.hot I l p.1 p.2)

noncomputable def pairs (Y W : Finset G) (j : G) :=
  (T.branch I l Y W j).image (fun p => ({p.1,p.2}:Finset G))

noncomputable def linkSet (i u : G) :=
  T.D.filter fun j => (i,j) ∈ T.pool I l ∧ T.has i j u

theorem branch_bound (Y W : Finset G) (j : G) :
    (T.branch I l Y W j).card ≤ 2*Y.card := by
  refine card_le_mul_card_image_of_maps_to (f:=Prod.fst)
    (fun _ h => (mem_product.mp (mem_filter.mp h).1).1) _ ?_
  intro x _
  refine le_trans (card_le_card ?_) (card_le_two (a:=(x,(T.f x j).1)) (b:=(x,(T.f x j).2)))
  rintro ⟨i,u⟩ h
  obtain ⟨mem,e⟩ := mem_filter.mp h
  obtain ⟨_,_,hit,_⟩ := mem_filter.mp mem
  change i = x at e
  subst i
  change T.has x j u at hit
  rw [mem_insert,mem_singleton]
  rcases hit with h|h
  · exact Or.inl (Prod.ext rfl h.symm)
  · exact Or.inr (Prod.ext rfl h.symm)

theorem branch_thin (Y W : Finset G) (j : G) {r : ℕ}
    (thin : ¬Petal.packing (T.pairs I l Y W j) r) :
    (T.branch I l Y W j).card ≤ (r*2)*(2+l) := by
  let S := T.branch I l Y W j
  have ne : ∀ s ∈ T.pairs I l Y W j, s.Nonempty := by
    intro s hs
    obtain ⟨p,_,rfl⟩ := mem_image.mp hs
    exact insert_nonempty _ _
  have bound : ∀ s ∈ T.pairs I l Y W j, s.card ≤ 2 := by
    intro s hs
    obtain ⟨p,_,rfl⟩ := mem_image.mp hs
    exact card_le_two
  obtain ⟨D,sz,hit⟩ := Petal.transversal _ ne bound thin
  let rows := fun x => S.filter fun p => p.1=x
  let cols := fun x => S.filter fun p => p.2=x
  have hl (x) : (rows x).card ≤ 2 := by
    have sub : rows x ⊆ T.branch I l {x} W j := by
      intro p hp
      obtain ⟨a,e⟩ := mem_filter.mp hp
      obtain ⟨b,c⟩ := mem_filter.mp a
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_singleton.mpr e,(mem_product.mp b).2⟩,c⟩
    simpa using (card_le_card sub).trans (T.branch_bound I l {x} W j)
  have hr (x) : (cols x).card ≤ l := by
    by_cases hot : T.hot I l j x
    · have empty : cols x = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro ⟨i,u⟩ h
        obtain ⟨a,e⟩ := mem_filter.mp h
        change u=x at e
        subst u
        obtain ⟨_,row,m,h1⟩ := mem_filter.mp a
        obtain ⟨v,rw⟩ := m.other
        exact no_double_in row rw h1 hot
      simp [empty]
    · apply le_trans _ (le_of_not_ge hot : (T.col I j x).card ≤ l)
      apply card_le_card_of_injOn Prod.fst
      · rintro ⟨i,u⟩ h
        obtain ⟨a,e⟩ := mem_filter.mp h
        change u=x at e
        subst u
        obtain ⟨_,row,m,_⟩ := mem_filter.mp a
        obtain ⟨v,rw⟩ := m.other
        exact mem_filter.mpr ⟨(members row).1,rw.rev.mem⟩
      intro a ha b hb e
      exact Prod.ext e ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have incl : S ⊆ D.biUnion (fun x => rows x ∪ cols x) := by
    intro p hp
    obtain ⟨x,hx,hD⟩ := hit _ (mem_image_of_mem (fun p : G × G => ({p.1,p.2} : Finset G)) hp)
    refine mem_biUnion.mpr ⟨x,hD,?_⟩
    rw [mem_insert,mem_singleton] at hx
    rcases hx with e|e
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,e.symm⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,e.symm⟩)
  exact (card_le_card incl).trans ((card_biUnion_le_card_mul _ _ (2+l)
    (fun x _ => (card_union_le _ _).trans (Nat.add_le_add (hl x) (hr x)))).trans
    (Nat.mul_le_mul_right _ sz))

theorem cut_count (Y W : Finset G) :
    (∑ i ∈ Y, ∑ u ∈ W, (T.linkSet I l i u).card) ≤
      Y.card*W.card*l + ∑ j ∈ T.D, (T.branch I l Y W j).card := by
  let p := fun (z : G × G) (j : G) =>
    (z.1,j) ∈ T.pool I l ∧ T.has z.1 j z.2 ∧ T.hot I l z.1 z.2
  have each (z : G × G) (_ : z ∈ Y ×ˢ W) :
      (T.linkSet I l z.1 z.2).card ≤ l+(T.D.filter (p z)).card := by
    by_cases h : T.hot I l z.1 z.2
    · apply Nat.le_add_left_of_le
      exact card_le_card (fun j h' => mem_filter.mpr
        ⟨(mem_filter.mp h').1,(mem_filter.mp h').2.1,(mem_filter.mp h').2.2,h⟩)
    · apply Nat.le_add_right_of_le
      apply le_trans _ (le_of_not_ge h : (T.col I z.1 z.2).card ≤ l)
      exact card_le_card (fun j h' => mem_filter.mpr
        ⟨(members (mem_filter.mp h').2.1).2.1,(mem_filter.mp h').2.2⟩)
  have e := sum_le_sum each
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_product,
    Greedy.double_count (Y ×ˢ W) T.D p,sum_product] at e
  exact e

end Tab.Table
#print axioms Tab.Table.cut_count
#print axioms Tab.Table.branch_thin

namespace Tab.Table
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {T : Table G} {M N I : Finset G} {r l L : ℕ} {p : Frame G}

theorem all_distinct (valid : Accurate T p M (8*r))
    (eq : I=T.D \ touched p M T.D N r)
    {i j u v} (h : (i,j) ∈ T.pool I l) (row : T.row i j u v) :
    j ≠ v := by
  rintro rfl
  subst I
  obtain ⟨hi,hj,_⟩ := members h
  have a := (mem_sdiff.mp hi).1
  have b := (mem_sdiff.mp hj).1
  have cost := row.cost valid a b
  rw [add_sub_add_right_eq_sub] at cost
  have ne : u ≠ i := by
    rintro rfl
    have n := T.different _ a _ b
    rcases row with e|e <;> rw [e] at n
    · exact n (Or.inl ⟨rfl,rfl⟩)
    exact n (Or.inr ⟨rfl,rfl⟩)
  exact (mem_sdiff.mp hi).2 (mem_filter.mpr
    ⟨a,u,(row.out a b).1,ne,cost.incl subset_union_left (by omega)⟩)

theorem cut [Fintype G] (valid : Accurate T p M (8*r))
    (eq : I=T.D \ touched p M T.D N r) (sat : Saturated p M T.D N r L)
    (pos : 1 ≤ r) (Y W : Finset G) {q k : ℕ} (qp : 0 < q)
    (room : (T.D.card:ℝ)*q < Real.exp ((k:ℝ)/(q:ℝ)^2)) :
    (∑ i ∈ Y, ∑ u ∈ W, (T.linkSet I l i u).card) ≤
      Y.card*W.card*l + T.D.card*((k*2)*(2+l)) +
        L*((Y.card+W.card)/q)*(2*Y.card) := by
  let F := T.pairs I l Y W
  let Z := T.D.filter fun j => Petal.packing (F j) k
  have pp : ∀ j ∈ Z, ∃ P : Finset (Finset G), P ⊆ F j ∧ k ≤ P.card ∧
      Set.PairwiseDisjoint (P : Set (Finset G)) id := fun j hj => (mem_filter.mp hj).2
  choose! P sub big dis using pp
  have checks : ∀ j ∈ Z, ∀ B ∈ P j, B.card ≤ 2 ∧ B ⊆ Y ∪ W := by
    intro j hj B hb
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (sub j hj hb)
    obtain ⟨x,y⟩ := mem_product.mp (mem_filter.mp hv).1
    exact ⟨card_le_two,insert_subset (mem_union_left _ x)
      (singleton_subset_iff.mpr (mem_union_right _ y))⟩
  obtain ⟨S,_,cost,hits⟩ := Selection.hit (Y ∪ W) Z P qp big dis checks
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _))
      (Nat.cast_nonneg _)) room)
  have got (j) (hj : j ∈ Z) :
      ∃ i ∈ S, ∃ u ∈ S, (i,j) ∈ T.pool I l ∧ T.has i j u := by
    obtain ⟨B,hb,bs⟩ := hits j hj
    obtain ⟨⟨i,u⟩,hu,rfl⟩ := mem_image.mp (sub j hj hb)
    obtain ⟨_,m,h,_⟩ := mem_filter.mp hu
    exact ⟨i,bs (mem_insert_self _ _),u,bs (mem_insert_of_mem (mem_singleton_self _)),m,h⟩
  have fresh : Z ⊆ T.D \ touched p M T.D N r := by
    intro j hj
    obtain ⟨_,_,_,_,m,_⟩ := got j hj
    rw [← eq]
    exact (members m).2.1
  have eligible : ∀ j ∈ Z, ∃ v ∈ T.D, v ≠ j ∧ p.Cheap (M ∪ S) (10*r) (j-v) := by
    intro j hj
    obtain ⟨i,hi,u,hu,m,h⟩ := got j hj
    obtain ⟨v,row⟩ := h.other
    have incl : I ⊆ T.D := by rw [eq]; exact sdiff_subset
    obtain ⟨a,b,_⟩ := members m
    have e := row.cost valid (incl a) (incl b)
    refine ⟨v,(row.out (incl a) (incl b)).2,(all_distinct valid eq m row).symm,?_⟩
    have diff := (p.mark (mem_union_right M hu)).sub (p.mark (mem_union_right M hi))
    rw [show j-v=i+j-(u+v)+(u-i) by abel]
    exact ((e.incl subset_union_left le_rfl).add diff).incl Subset.rfl (by omega)
  have zc : Z.card ≤ L*((Y.card+W.card)/q) := by
    refine (sat.noGain fresh eligible).trans (Nat.mul_le_mul_left _ ?_)
    exact (Nat.le_div_iff_mul_le qp).mpr (by rw [mul_comm]; exact cost.trans (card_union_le _ _))
  have row (j) (hj : j ∈ T.D) : (T.branch I l Y W j).card ≤
      (k*2)*(2+l) + (if j ∈ Z then 2*Y.card else 0) := by
    by_cases hz : j ∈ Z
    · rw [if_pos hz]; exact Nat.le_add_left_of_le (T.branch_bound I l Y W j)
    rw [if_neg hz,add_zero]
    exact T.branch_thin I l Y W j (fun a => hz (mem_filter.mpr ⟨hj,a⟩))
  have total := sum_le_sum row
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at total
  have h : T.D.filter (fun j => j ∈ Z) ⊆ Z := fun _ a => (mem_filter.mp a).2
  refine (T.cut_count I l Y W).trans ?_
  rw [add_assoc]
  exact Nat.add_le_add_left (total.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ ((card_le_card h).trans zc)) _)) _

end Tab.Table
#print axioms Tab.Table.cut

end Green27.Sparse

end

/- 38. Green27.TableStage -/
section

namespace Green27.Sparse
open Finset

namespace Tab
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def emptyFrame (G : Type*) [AddCommGroup G] : Frame G :=
  ⟨∅,∅,1,1,by decide,by decide⟩

theorem plain {M : Finset G} {r : ℕ} {x : G}
    (h : (emptyFrame G).Cheap M r x) : Word M r x := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  obtain ⟨w,_,rfl⟩ := ha
  have zero : (∑ i : (emptyFrame G).B, w i • i.val) = 0 := by
    have he : IsEmpty (emptyFrame G).B := by
      refine ⟨fun i => ?_⟩
      exact notMem_empty i.val i.property
    exact Finset.sum_of_isEmpty _
  rw [zero,zero_add] at e
  rw [e]; simpa [emptyFrame] using hb

structure Boot (A M D : Finset G) (U L j : ℕ) : Prop where
  st : Stage (emptyFrame G) A M D (32^j)
  debit : U*j + 3*D.card ≤ 3*A.card
  count : L*M.card ≤ A.card*j

theorem maximal_stage (A : Finset G) (U L : ℕ) (up : 0 < U) :
    ∃ M D j, Boot A M D U L j ∧ ∀ N, Saturated (emptyFrame G) M D N (32^j) L →
      (touched (emptyFrame G) M D N (32^j)).card < U := by
  classical
  let candidates := (range (3*A.card+1)).filter fun j => ∃ M D, Boot A M D U L j
  have init : Boot A ∅ A U L 0 := by
    refine ⟨⟨by simp,fun z hz => ⟨z,hz,by rw [sub_self];exact Frame.zero _⟩,
      fun z hz => ⟨z,hz,by rw [sub_self];exact Frame.zero _⟩⟩,by simp,by simp⟩
  have zero : 0 ∈ candidates := mem_filter.mpr
    ⟨mem_range.mpr (by omega),∅,A,init⟩
  obtain ⟨j,hj,top⟩ := candidates.exists_max_image id ⟨_,zero⟩
  obtain ⟨_,M,D,boot⟩ := mem_filter.mp hj
  refine ⟨M,D,j,boot,?_⟩
  intro N sat
  by_contra! large
  obtain ⟨D',ok,shrink⟩ := contract boot.st N
  have bill := sat.cost
  have d := boot.debit
  have c := boot.count
  have m : D.card ≤ A.card := by omega
  have steps : U*(j+1)+3*D'.card ≤ 3*A.card := by
    rw [Nat.mul_succ]; omega
  have change : Boot A (M ∪ N) D' U L (j+1) := by
    refine ⟨by rw [pow_succ'];exact ok,steps,?_⟩
    refine (Nat.mul_le_mul_left L (card_union_le _ _)).trans ?_
    have h' : (touched (emptyFrame G) M D N (32^j)).card ≤ D.card :=
      card_le_card (filter_subset _ _)
    rw [mul_add,Nat.mul_succ]
    omega
  have bound : j+1 ≤ 3*A.card := by
    have e := Nat.le_mul_of_pos_left (j+1) up
    omega
  have bad : j+1 ≤ j := top _ (mem_filter.mpr
    ⟨mem_range.mpr (by omega : j+1 < 3*A.card+1),_,_,change⟩)
  omega

end Tab
#print axioms Tab.maximal_stage

namespace Tab
noncomputable section

def U (n : ℕ) := ⌈(n:ℝ)^(1-beta)/10⌉₊
def L (n : ℕ) := up n (1/2+4*alpha)
def light (n : ℕ) := up n 0.4999999
def split (n : ℕ) := up n 0.999999
def budget₁ (n : ℕ) := up n 0.499999
def groups (n : ℕ) := up n 0.0000015
def budget₂ (n : ℕ) := up n 0.50001
def spare (n : ℕ) := up n 0.9999995
def width (n : ℕ) := up n 0.499994

variable {n : ℕ}
theorem u_bounds (s : Scale n) :
    0 < U n ∧ (n:ℝ)^(1-beta)/10 ≤ U n ∧
    (U n:ℝ) ≤ (n:ℝ)^(1-beta)/5 := by
  have p := Real.rpow_pos_of_pos s.pos (1-beta)
  have b : (10:ℝ) ≤ (n:ℝ)^(1-beta) :=
    ((s.const (by norm_num : (0:ℝ)≤10) (by norm_num)).up s (by norm_num [gap,beta])).2
  have l : (n:ℝ)^(1-beta)/10 ≤ U n := Nat.le_ceil _
  have e : (U n:ℝ) < (n:ℝ)^(1-beta)/10+1 := Nat.ceil_lt_add_one (by positivity)
  have a : (0:ℝ)<U n := lt_of_lt_of_le (by positivity) l
  exact ⟨by exact_mod_cast a,l,by linarith⟩

theorem Boot.limit {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A M D : Finset G} {j} (st : Boot A M D (U A.card) (L A.card) j)
    (s : Scale A.card) :
    D.card ≤ A.card ∧ (j:ℝ) ≤ 30*(A.card:ℝ)^beta ∧
      (M.card:ℝ) ≤ 30*(A.card:ℝ)^(1/2-alpha+beta) := by
  have debit := st.debit
  have p := s.pos
  have c : (U A.card:ℝ)*j ≤ 3*A.card := by
    exact_mod_cast (show U A.card*j ≤ 3*A.card by omega)
  have e := mul_le_mul_of_nonneg_right (u_bounds s).2.1 (Nat.cast_nonneg j : (0:ℝ)≤_)
  have bound : (j:ℝ) ≤ 30*(A.card:ℝ)^beta := by
    rw [Real.rpow_sub p,Real.rpow_one] at e
    apply le_of_mul_le_mul_left _ (div_pos p (Real.rpow_pos_of_pos p beta))
    have id : ((A.card:ℝ)/(A.card:ℝ)^beta) * (30*(A.card:ℝ)^beta) = 30*A.card := by
      have := Real.rpow_pos_of_pos p beta
      field_simp
    rw [id]
    linarith
  refine ⟨by omega,bound,?_⟩
  have q := s.round (a:=1/2+4*alpha) (by norm_num [alpha])
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos p (1/2+4*alpha))
  have count : (L A.card:ℝ) * M.card ≤ (A.card:ℝ)*j := by exact_mod_cast st.count
  refine (mul_le_mul_of_nonneg_right q.2.1 (Nat.cast_nonneg M.card : (0:ℝ)≤_)).trans
    (count.trans ((mul_le_mul_of_nonneg_left bound p.le).trans ?_))
  rw [mul_left_comm (A.card:ℝ),mul_left_comm _ (30:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  conv_lhs => lhs; rw [← Real.rpow_one (A.card:ℝ)]
  rw [← Real.rpow_add p,← Real.rpow_add p]
  exact Real.rpow_le_rpow_of_exponent_le s.lt.le (by norm_num [alpha,beta])

theorem Boot.fine {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A M D : Finset G} {j} (st : Boot A M D (U A.card) (L A.card) j)
    (s : Scale A.card) {P : Finset G} (hp : P.card ≤ 2*budget₁ A.card+1) :
    FineBounds A.card (M ∪ P).card 0 (20*32^j) 1 1000 := by
  have p := s.pos
  obtain ⟨_,eb,bill⟩ := st.limit s
  have a := s.round (a:=0.499999) (by norm_num)
  have m := (a.2.2.up s (show (0.499999:ℝ)+gap ≤ 1/2-alpha+beta by norm_num [gap,alpha,beta])).2
  have h : (P.card:ℝ) ≤ 2*(up A.card 0.499999:ℝ)+1 := by exact_mod_cast hp
  have b : 1 ≤ (A.card:ℝ)^(1/2-alpha+beta) :=
    Real.one_le_rpow s.lt.le (by norm_num [alpha,beta])
  have c : ((M ∪ P).card:ℝ) ≤ (M.card:ℝ)+P.card := by exact_mod_cast card_union_le M P
  refine ⟨by linarith, by push_cast; positivity,?_,?_⟩
  · push_cast
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
    have l₁ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<20)
    have l₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)
    have one := Real.one_le_rpow s.lt.le (show 0 ≤ beta by norm_num [beta])
    linarith only [l₁,eb,one,mul_le_mul_of_nonneg_left l₂ (Nat.cast_nonneg j : (0:ℝ)≤_)]
  · rw [Nat.cast_one]
    exact Real.one_le_rpow s.lt.le (by norm_num)

end
end Tab
#print axioms Tab.Boot.fine

namespace Tab
variable {n m : ℕ}
theorem ext_size (s : Scale n) :
    (↑(2*budget₂ n:ℕ):ℝ) ≤ (n:ℝ)^(0.50002:ℝ) ∧
    (↑(U n+2*spare n:ℕ):ℝ) ≤ (n:ℝ)^(1-beta) := by
  have two := s.const (by norm_num : (0:ℝ)≤2) (by norm_num)
  have a := s.round (a:=0.50001) (by norm_num)
  have b := s.round (a:=0.9999995) (by norm_num)
  push_cast
  refine ⟨((two.prod a.2.2 s).up s (by norm_num [gap])).2,?_⟩
  have e := (((s.const (by norm_num : (0:ℝ)≤4) (by norm_num)).prod b.2.2 s).up s
    (b:=1-beta) (by norm_num [gap,beta])).2
  change (U n:ℝ) + 2 * (up n 0.9999995:ℝ) ≤ _
  linarith only [(u_bounds s).2.2,e,Nat.cast_nonneg (U n) (α:=ℝ)]

theorem deal (s : Scale n) (mle : m ≤ n) :
    Deal m (light n) (split n) (L n) (budget₁ n) (groups n) (budget₂ n) (spare n) (width n) := by
  obtain ⟨pp₁,L₁,_⟩ := s.round (a:=0.499999) (by norm_num)
  obtain ⟨_,L₂,c₂⟩ := s.round (a:=0.0000015) (by norm_num)
  obtain ⟨pp₃,L₃,_⟩ := s.round (a:=0.4999999) (by norm_num)
  obtain ⟨_,L₄,_⟩ := s.round (a:=0.999999) (by norm_num)
  obtain ⟨_,L₅,c₅⟩ := s.round (a:=0.499994) (by norm_num)
  obtain ⟨_,L₆,_⟩ := s.round (a:=0.50001) (by norm_num)
  obtain ⟨_,L₇,_⟩ := s.round (a:=0.9999995) (by norm_num)
  have w := (s.round (a:=1/2+4*alpha) (by norm_num [alpha])).2.2
  have mc : Cost n m 1 := ⟨by positivity,by simpa using (Nat.cast_le (α:=ℝ)).mpr mle⟩
  have two := s.const (by norm_num : (0:ℝ)≤2) (by norm_num)
  have eight := s.const (by norm_num : (0:ℝ)≤8) (by norm_num)
  have prod (x y : ℕ) {u v : ℝ} (b₁ : (n:ℝ)^u ≤ x) (b₂ : (n:ℝ)^v ≤ y) :
      (n:ℝ)^(u+v) ≤ (x:ℝ)*y := by
    rw [Real.rpow_add s.pos]
    exact mul_le_mul b₁ b₂ (Real.rpow_nonneg s.pos.le _) (Nat.cast_nonneg _)
  have f := ((two.prod c₂ s).sum two s (d:=0.0000016)
    (by norm_num [gap]) (by norm_num [gap])).times 2 s
  have t := c₅.sum (two.prod w s) s (d:=0.50000001)
    (by norm_num [gap]) (by norm_num [gap,alpha])
  refine ⟨pp₁,pp₃,?_,?_,?_,?_⟩
  · have z := mul_le_mul (prod _ _ L₁ L₂) L₃ (Real.rpow_nonneg s.pos.le _)
      (by positivity)
    rw [← Real.rpow_add s.pos] at z
    have h := ((mc.prod eight s).up s
      (b:=0.499999+0.0000015+0.4999999) (by norm_num [gap])).2.trans z
    exact_mod_cast h
  · have a := f.prod ((two.prod c₅ s).prod (two.prod w s) s) s
    have b := (a.up s (b:=0.999999) (by norm_num [gap,alpha])).2.trans L₄
    exact_mod_cast b
  · have a := f.prod (mc.prod (eight.prod (mc.prod t s) s) s) s
    have b := mul_le_mul L₆ (prod _ _ L₇ L₄) (Real.rpow_nonneg s.pos.le _) (Nat.cast_nonneg _)
    rw [← Real.rpow_add s.pos] at b
    have c := lt_of_le_of_lt a.2 ((Real.rpow_lt_rpow_of_exponent_lt s.lt
      (by norm_num [gap])).trans_le b)
    exact_mod_cast c
  · have b := mul_le_mul L₆ (prod _ _ L₇ L₅) (Real.rpow_nonneg s.pos.le _) (Nat.cast_nonneg _)
    rw [← Real.rpow_add s.pos] at b
    have c := lt_of_le_of_lt (mc.prod mc s).2
      ((Real.rpow_lt_rpow_of_exponent_lt s.lt (by norm_num)).trans_le b)
    exact_mod_cast c

end Tab
#print axioms Tab.deal

namespace Tab
open Field
variable {p : ℕ} [Fact p.Prime] {A M D : Finset (ZMod p)} {j : ℕ}

theorem Boot.orders (st : Boot A M D (U A.card) (L A.card) j)
    (s : Scale A.card) (large : (3+4*Real.log 128)*Real.sqrt A.card < Real.log p) :
    (emptyFrame (ZMod p)).Orders M (32^j) := by
  let H := 20*32^j
  have b : FineBounds A.card M.card 0 H 1 1000 :=
    by simpa [H] using st.fine s (P:=∅) (by simp)
  let F : Frame (ZMod p) := ⟨M,∅,H,1,by unfold H; positivity,by decide⟩
  have allow : Allowance A.card F.B.card F.S.card F.b F.s 1000 := by
    have e := standard_bounds (by norm_num) s.big b
    have pos : 1 ≤ H := by change 0 < 20*(32:ℕ)^j; positivity
    simpa [F, max_eq_left pos, max_eq_left (by norm_num : (1:ℝ) ≤ 1000)] using e
  obtain ⟨t,sm⟩ := Extend.order s ((s.const (by norm_num : (0:ℝ) ≤ 1000+200) (by norm_num)).2)
    allow (r:=1) (by decide) (by exact Nat.one_le_pow _ _ (by decide))
    (M:=∅) (by simp) large
  refine ⟨t,fun z hz => sm z ⟨z,0,?_,Word.empty,by simp⟩⟩
  change Word M (20*32^j*1) z
  exact (plain hz).raise (by omega)

theorem Boot.finished (st : Boot A M D (U A.card) (L A.card) j)
    (s : Scale A.card) (nus : NoUniqueSums A)
    {B C R : Finset (ZMod p)}
    (b : B.card ≤ 2*budget₁ A.card+1)
    (hc : C.card ≤ 2*budget₂ A.card) (hr : R.card ≤ U A.card+2*spare A.card)
    (covers : ∀ z ∈ A, (emptyFrame (ZMod p)).Given C (M ∪ B) (20*32^j) z ∨
      ∃ x ∈ R, (emptyFrame (ZMod p)).Cheap (M ∪ B) (20*32^j) (z-x)) :
    Real.log p ≤ (3+4*Real.log 128)*Real.sqrt A.card := by
  have rep : PartialRepresentation A C R (M ∪ B) ∅ (20*32^j) 1 := by
    intro z hz
    rcases covers z hz with ⟨u,hu,v,hv,h⟩|⟨x,hx,h⟩
    · exact Or.inl ⟨_,hu,_,hv,_,0,plain h,Word.empty,by abel⟩
    · exact Or.inr ⟨_,hx,_,0,plain h,Word.empty,by abel⟩
  have cond : max (1000:ℝ) 1 + 200 ≤ (A.card:ℝ)^gap :=
    (s.const (by norm_num) (by norm_num)).2
  exact extension_large s (by norm_num) cond nus
    ((Nat.cast_le.mpr hc).trans (ext_size s).1)
    ((Nat.cast_le.mpr hr).trans (ext_size s).2)
    (st.fine s b) rep

structure Residual (A : Finset (ZMod p)) where
  T : Table (ZMod p)
  M : Finset (ZMod p)
  N : Finset (ZMod p)
  I : Finset (ZMod p)
  j : ℕ
  boot : Boot A M T.D (U A.card) (L A.card) j
  size : U A.card < T.D.card
  sat : Saturated (emptyFrame (ZMod p)) M T.D N (32^j) (L A.card)
  valid : Accurate T (emptyFrame (ZMod p)) M (8*32^j)
  keep : I = T.D \ touched (emptyFrame (ZMod p)) M T.D N (32^j)
  loss : (touched (emptyFrame (ZMod p)) M T.D N (32^j)).card < U A.card
  no : ¬T.ChartWitness (emptyFrame (ZMod p)) M I (32^j) (light A.card) (split A.card)

/-- Start with the whole NUS set. If its logarithm violates the fixed
bound, only the non-conflict table can survive. -/
theorem residual (s : Scale A.card) (nus : NoUniqueSums A)
    (large : (3+4*Real.log 128)*Real.sqrt A.card < Real.log p) : Nonempty (Residual A) := by
  classical
  obtain ⟨M,D,j,st,best⟩ := maximal_stage A (U A.card) (L A.card) (u_bounds s).1
  by_cases small : D.card ≤ U A.card
  · exfalso
    apply large.not_ge
    apply st.finished s nus (B:=∅) (C:=∅) (R:=D) (by simp) (by simp) (by omega)
    intro z hz
    obtain ⟨x,hx,e⟩ := st.st.cover _ hz
    exact Or.inr ⟨x,hx,e.incl subset_union_left (by omega)⟩
  obtain ⟨T,eq,valid⟩ := prepare nus st.st (st.orders s large)
  subst D
  obtain ⟨N,sat⟩ := saturate (emptyFrame (ZMod p)) M T.D (32^j) (L A.card)
  have loss := best N sat
  let I := T.D \ touched (emptyFrame (ZMod p)) M T.D N (32^j)
  refine ⟨⟨T,M,N,I,j,st,lt_of_not_ge small,sat,valid,rfl,loss,?_⟩⟩
  intro w
  obtain ⟨B,C,R,b,c,a,old⟩ := chart_reduction nus st.st valid sat rfl w (deal s (st.limit s).1)
  exact large.not_ge (st.finished s nus b c (le_trans a (Nat.add_le_add_right loss.le _)) old)

end Tab
#print axioms Tab.residual

end Green27.Sparse

end

/- 39. Green27.TableBounds -/
section

namespace Green27.Sparse
open Finset

noncomputable section
theorem Cost.smaller {n : ℕ} {a x y : ℝ} (c : Cost n x a)
    (pos : 0 ≤ y) (small : y ≤ x) : Cost n y a := ⟨pos,small.trans c.2⟩

namespace Tab
variable {n : ℕ}

def r₀ (n : ℕ) := up n 0.00000007
def q₀ (n : ℕ) := up n 0.00000003
def cutExp : ℝ := 0.500000001
def rectExp : ℝ := 1.49999999
def entryExp : ℝ := 0.50000000005
def lossExp : ℝ := 2-0.8*beta

theorem upperL (s : Scale n) : Cost n (L n) (1/2+4*alpha+gap) :=
  (s.round (a:=1/2+4*alpha) (by norm_num [alpha])).2.2
theorem lowL (s : Scale n) : Cost n (light n) (0.4999999+gap) :=
  (s.round (a:=0.4999999) (by norm_num)).2.2
theorem inv_size (s : Scale n) : (n:ℝ)^((1:ℝ)-2*beta) ≤ U n := by
  have b := (u_bounds s).2.1
  have c := s.const (by norm_num : (0:ℝ) ≤ 10) (by norm_num)
  apply le_trans _ b
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<10)]
  exact (((s.npow (1-2*beta)).prod c s).up s (by norm_num [beta,gap])).2

theorem arithmetic {m x y : ℕ} (s : Scale n) (hm : m ≤ n)
    (hx : Cost n x cutExp) (hy : Cost n y cutExp) :
    Cost n ((x*y*light n + m*((r₀ n*2)*(2+light n)) +
       L n*((x+y)/q₀ n)*(2*x) : ℕ) : ℝ) rectExp := by
  have pos := (s.round (a:=0.00000003) (by norm_num)).1
  have low := (s.round (a:=0.00000003) (by norm_num)).2.1
  have two := s.const (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have m' : Cost n m 1 := ⟨Nat.cast_nonneg _,by simpa using (Nat.cast_le (α:=ℝ)).mpr hm⟩
  have r : Cost n (r₀ n) (0.00000007+gap) :=
    (s.round (a:=0.00000007) (by norm_num)).2.2
  have uv := (hx.prod hy s).prod (lowL s) s
  have sum := two.sum (lowL s) s (d:=0.499999901) (by norm_num [gap]) (by norm_num [gap])
  have mpart := m'.prod ((r.prod two s).prod sum s) s
  have div : (↑((x+y)/q₀ n:ℕ):ℝ) ≤ ((x:ℝ)+y)/(q₀ n:ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast (show 0<q₀ n from pos))]
    exact_mod_cast Nat.div_mul_le_self (x+y) (q₀ n)
  have u := (hx.sum hy s (d:=cutExp+gap) le_rfl le_rfl).over s low
  have part := ((upperL s).prod (u.smaller (Nat.cast_nonneg _) div) s).prod (two.prod hx s) s
  have first := uv.sum mpart s (d:=1.49999998)
    (by norm_num [gap,cutExp]) (by norm_num [gap])
  have all := first.sum part s (d:=rectExp) (by norm_num [gap,rectExp])
    (by norm_num [gap,rectExp,cutExp,alpha])
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  exact all

variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
namespace Residual
variable (w : Residual A)

def rows := w.T.pool w.I (light A.card)
theorem incl : w.I ⊆ w.T.D := by rw [w.keep]; exact sdiff_subset
theorem bounds (s : Scale A.card) :
    (A.card:ℝ)^((1:ℝ)-2*beta) ≤ w.T.D.card ∧ w.T.D.card ≤ A.card :=
  ⟨(inv_size s).trans (Nat.cast_le.mpr w.size.le),(w.boot.limit s).1⟩

theorem missing (s : Scale A.card) :
    Cost A.card (((w.T.D ×ˢ w.T.D) \ w.rows).card) lossExp := by
  have h := w.T.pool_loss w.valid w.incl w.no
  have loss : (w.T.D \ w.I).card ≤ U A.card := by
    rw [w.keep]
    have sub : w.T.D \ (w.T.D \ touched (emptyFrame _) w.M w.T.D w.N (32^w.j)) ⊆
        touched (emptyFrame _) w.M w.T.D w.N (32^w.j) := by
      intro x hx
      by_contra no
      exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,no⟩)
    exact (card_le_card sub).trans w.loss.le
  have m : Cost A.card w.T.D.card 1 :=
    ⟨Nat.cast_nonneg _,by simpa using (Nat.cast_le (α:=ℝ)).mpr (w.bounds s).2⟩
  have u : Cost A.card (w.T.D \ w.I).card (1-beta) := by
    refine ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr loss).trans ?_⟩
    linarith [(u_bounds s).2.2, Real.rpow_nonneg s.pos.le (1-beta)]
  have b : Cost A.card (split A.card) (0.999999+gap) :=
    (s.round (a:=0.999999) (by norm_num)).2.2
  have z := (m.prod u s).sum m s (d:=2-beta+gap)
    (by norm_num [gap,beta]) (by norm_num [gap,beta])
  have y := z.sum (m.prod b s) s (d:=2-beta+2*gap)
    (by norm_num [gap,beta]) (by norm_num [gap,beta])
  have t := ((s.const (by norm_num : (0:ℝ) ≤ 10) (by norm_num)).prod y s).up s
    (b:=lossExp) (by norm_num [gap,beta,lossExp])
  exact t.smaller (Nat.cast_nonneg _) (by exact_mod_cast h)

theorem entry (s : Scale A.card) {i} (hi : i ∈ w.I) (u) :
    Cost A.card (w.T.col w.I i u).card entryExp := by
  have limit : (w.T.col w.I i u).card ≤ 2 * L A.card := by
    rw [w.keep] at hi ⊢
    exact w.T.cap_col w.valid w.sat w.boot.st.pos i hi u
  have h := ((s.const (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).prod (upperL s) s).up s
    (b:=entryExp) (by norm_num [gap,alpha,entryExp])
  exact h.smaller (Nat.cast_nonneg _) (by exact_mod_cast limit)

theorem rectangle (s : Scale A.card) (Y W : Finset (ZMod p))
    (hy : Cost A.card Y.card cutExp) (hw : Cost A.card W.card cutExp) :
    Cost A.card (↑(∑ i ∈ Y, ∑ u ∈ W, (w.T.linkSet w.I (light A.card) i u).card):ℝ)
      rectExp := by
  have q := s.round (a:=0.00000003) (by norm_num)
  have k := s.round (a:=0.00000007) (by norm_num)
  have room : (w.T.D.card:ℝ)*q₀ A.card <
      Real.exp ((r₀ A.card:ℝ)/(q₀ A.card:ℝ)^2) :=
    Extend.room_gen s (Nat.cast_le.mpr (w.bounds s).2) q.1 q.2.2 (by norm_num [gap]) k.2.1
      (by norm_num [gap])
  have h := Table.cut (l:=light A.card) w.valid w.keep w.sat w.boot.st.pos Y W q.1 room
  exact (arithmetic s (w.bounds s).2 hy hw).smaller (Nat.cast_nonneg _) (Nat.cast_le.mpr h)

end Residual
end Tab
end
#print axioms Tab.Residual.rectangle
#print axioms Tab.Residual.missing

end Green27.Sparse

end

/- 40. Green27.Resolution -/
section

/-!
Finite auxiliary estimates for the manuscript.
The first theorem supplies the deterministic rectangle-to-three-step
estimate, independently of any asymptotic parameter choices.
The second identity keeps the survival term in the perturbed path kernel.
-/
open Finset
namespace Green27.Resolution

variable {ι : Type*} [Fintype ι]

theorem triple_bound
    (B : ι → ι → ℝ) (x z : ι) (r d u L : ℝ) (s : ℕ)
    (hB : ∀ i j, 0 ≤ B i j) (hu : ∀ i j, B i j ≤ u)
    (hr : ∀ i, ∑ j, B i j ≤ r)
    (hc : ∀ j, ∑ i, B i j ≤ r)
    (r0 : 0 ≤ r) (d0 : 0 < d) (u0 : 0 ≤ u)
    (hs : r ≤ (s:ℝ) * d)
    (rect : ∀ X Y : Finset ι, X.card ≤ s → Y.card ≤ s →
      ∑ i ∈ X, ∑ j ∈ Y, B i j ≤ L) :
    ∑ i, ∑ j, B x i * B i j * B j z ≤ 2 * d * r^2 + u^2 * L := by
  let X := univ.filter (fun i => d < B x i)
  let Y := univ.filter (fun j => d < B j z)
  have size (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (hf' : ∑ i, f i ≤ r) :
      (univ.filter (fun i => d < f i)).card ≤ s := by
    let T := univ.filter (fun i => d < f i)
    have bound : (T.card:ℝ) * d ≤ (s:ℝ) * d := calc
      _ = ∑ _i ∈ T, d := by simp
      _ ≤ ∑ i ∈ T, f i := sum_le_sum fun i hi => (mem_filter.mp hi).2.le
      _ ≤ ∑ i, f i := sum_le_sum_of_subset_of_nonneg (subset_univ T)
          (fun i _ _ => hf i)
      _ ≤ _ := hf'.trans hs
    have : (T.card:ℝ) ≤ (s:ℝ) := le_of_mul_le_mul_right bound d0
    exact_mod_cast this
  have sx : X.card ≤ s := size (B x) (hB x) (hr x)
  have sy : Y.card ≤ s := size (fun j => B j z) (fun j => hB j z) (hc z)
  have row : (∑ i, ∑ j, B x i * B i j) ≤ r^2 := calc
    _ = ∑ i, B x i * ∑ j, B i j := by simp only [mul_sum]
    _ ≤ ∑ i, B x i * r := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hr i) (hB x i)
    _ ≤ r^2 := by rw [← sum_mul, sq]; exact mul_le_mul_of_nonneg_right (hr x) r0
  have col : (∑ i, ∑ j, B i j * B j z) ≤ r^2 := calc
    _ = ∑ j, (∑ i, B i j) * B j z := by rw [sum_comm]; simp only [sum_mul]
    _ ≤ ∑ j, r * B j z := sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hc j) (hB j z)
    _ ≤ r^2 := by rw [← mul_sum, sq]; exact mul_le_mul_of_nonneg_left (hc z) r0
  have cut : (∑ i, ∑ j, if d < B x i then (if d < B j z then B i j else 0)
            else 0) ≤ L := by
    have h := rect X Y sx sy
    unfold X Y at h
    simp only [sum_filter] at h
    simp only [Finset.sum_ite_irrel, sum_const_zero]
    exact h
  have pt (i j : ι) : B x i * B i j * B j z ≤
      d * (B i j * B j z) + d * (B x i * B i j) +
      u^2 * (if d < B x i then (if d < B j z then B i j else 0) else 0) := by
    have hi := hB x i
    have hj := hB j z
    have hm := hB i j
    by_cases h : d < B x i
    · by_cases h' : d < B j z
      · simp only [if_pos h, if_pos h']
        have hx := mul_le_mul_of_nonneg_right (mul_le_mul (hu x i) (hu j z) hj u0) hm
        nlinarith [mul_nonneg d0.le (mul_nonneg hm hj), mul_nonneg d0.le (mul_nonneg hi hm)]
      · simp only [if_pos h, if_neg h', mul_zero, add_zero]
        nlinarith [mul_le_mul_of_nonneg_left (le_of_not_gt h') (mul_nonneg hi hm),
          mul_nonneg d0.le (mul_nonneg hm hj)]
    · simp only [if_neg h, mul_zero, add_zero]
      nlinarith [mul_le_mul_of_nonneg_right (le_of_not_gt h) (mul_nonneg hm hj),
        mul_nonneg d0.le (mul_nonneg hi hm)]
  refine le_trans (sum_le_sum (fun i _ => sum_le_sum (fun j _ => pt i j))) ?_
  simp only [sum_add_distrib, ← mul_sum]
  simp only [← mul_sum] at row
  linarith [mul_le_mul_of_nonneg_left col d0.le, mul_le_mul_of_nonneg_left row d0.le,
    mul_le_mul_of_nonneg_left cut (sq_nonneg u)]

theorem survival_excess {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P K : Module.End ℝ V) (v g : V) (h : ℕ) :
    (K ^ h) (v + g) = (P ^ h) v + (K ^ h) g +
      ∑ i ∈ range h, (K ^ i) ((K - P) ((P ^ (h - 1 - i)) v)) := by
  induction h generalizing v g with
  | zero => simp
  | succ h ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply,
        Module.End.mul_apply, map_add]
    rw [show K v = P v + (K - P) v by simp]
    rw [add_right_comm, map_add, ih (P v) (K g)]
    rw [sum_range_succ]
    have eq : (∑ i ∈ range h, (K ^ i) ((K - P) ((P ^ (h - 1 - i)) (P v)))) =
        ∑ i ∈ range h, (K ^ i) ((K - P) ((P ^ (h + 1 - 1 - i)) v)) := by
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      rw [show h + 1 - 1 - i = h - 1 - i + 1 by omega, pow_succ,
          Module.End.mul_apply]
    rw [eq]
    simp [add_assoc]

#print axioms triple_bound
#print axioms survival_excess
end Green27.Resolution

end

/- 41. Green27.WalkBound -/
section

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
variable (w : Residual A)
abbrev massN := w.T.D.card
abbrev links := w.T.linkSet w.I (light A.card)
def matN (x y : ZMod p) :=
  (if x ∈ w.T.D ∧ y ∈ w.T.D then 1 else 0) + (w.links x y).card
def mat (x y : ZMod p) : ℝ := (w.matN x y:ℝ)/w.massN

theorem size_pos : 0 < w.massN := lt_of_le_of_lt (Nat.zero_le _) w.size

theorem link_rows (x : ZMod p) : (∑ y, (w.links x y).card) ≤ w.massN*2 := by
  unfold links Table.linkSet
  rw [Greedy.double_count univ w.T.D
    (fun y j => (x,j) ∈ w.T.pool w.I (light A.card) ∧ w.T.has x j y)]
  apply le_trans (sum_le_card_nsmul _ _ 2 _)
  · exact le_rfl
  intro j _
  refine le_trans (card_le_card ?_) (card_le_two
    (a:=(w.T.f x j).1) (b:=(w.T.f x j).2))
  intro y hy
  rw [mem_insert,mem_singleton]
  exact (mem_filter.mp hy).2.2.imp Eq.symm Eq.symm

theorem link_cols (y : ZMod p) : (∑ x, (w.links x y).card) ≤ w.massN*8 := by
  let sets := fun x => ({x} : Finset (ZMod p)) ×ˢ w.links x y
  have dis : Set.PairwiseDisjoint (↑(univ : Finset (ZMod p)) : Set (ZMod p)) sets := by
    intro x _ z _ ne
    exact disjoint_left.mpr fun _ h k => ne
      ((mem_singleton.mp (mem_product.mp h).1).symm.trans (mem_singleton.mp (mem_product.mp k).1))
  have sub : univ.biUnion sets ⊆
      (w.T.D ×ˢ w.T.D).filter fun z => w.T.has z.1 z.2 y := by
    rintro ⟨i,j⟩ h
    obtain ⟨x,_,h⟩ := mem_biUnion.mp h
    have e : i=x := mem_singleton.mp (mem_product.mp h).1
    subst i
    obtain ⟨a,b,c⟩ := mem_filter.mp (mem_product.mp h).2
    exact mem_filter.mpr ⟨mem_product.mpr ⟨w.incl (Table.members b).1,a⟩,c⟩
  have bound := (card_le_card sub).trans (w.T.incidence_cap y)
  rw [card_biUnion dis] at bound
  simpa [sets] using bound

theorem mass {g : ZMod p → ℕ} (bound : ∑ x, g x ≤ w.massN*9) :
    ∑ x, (g x:ℝ)/(w.massN:ℝ) ≤ 9 := by
  have pos := w.size_pos
  rw [← sum_div, ← Nat.cast_sum,div_le_iff₀ (by positivity)]
  exact_mod_cast (by rw [mul_comm]; exact bound : (∑ x, g x) ≤ 9*w.massN)

theorem mat_row (x : ZMod p) : (∑ y, w.mat x y) ≤ 9 := by
  apply w.mass (g:=w.matN x)
  unfold matN
  rw [sum_add_distrib,← Greedy.cardif]
  have sub : univ.filter (fun y => x ∈ w.T.D ∧ y ∈ w.T.D) ⊆ w.T.D :=
    fun _ h => (mem_filter.mp h).2.2
  have b : (univ.filter (fun y => x ∈ w.T.D ∧ y ∈ w.T.D)).card ≤ w.massN := card_le_card sub
  have h := w.link_rows x
  omega

theorem mat_col (y : ZMod p) : (∑ x, w.mat x y) ≤ 9 := by
  apply w.mass (g:=fun x => w.matN x y)
  unfold matN
  rw [sum_add_distrib,← Greedy.cardif]
  have sub : univ.filter (fun x => x ∈ w.T.D ∧ y ∈ w.T.D) ⊆ w.T.D :=
    fun _ h => (mem_filter.mp h).2.1
  have b : (univ.filter (fun x => x ∈ w.T.D ∧ y ∈ w.T.D)).card ≤ w.massN := card_le_card sub
  have h := w.link_cols y
  omega

theorem mat_pos (x y : ZMod p) : 0 ≤ w.mat x y := by unfold mat; positivity

theorem mat_entry (s : Scale A.card) (x y : ZMod p) :
    Cost A.card (w.mat x y) (-0.49999999994) := by
  have l : Cost A.card (w.links x y).card entryExp := by
    by_cases e : x ∈ w.I
    · refine (w.entry s e y).smaller (by positivity) (Nat.cast_le.mpr (card_le_card ?_))
      intro j h
      exact mem_filter.mpr ⟨(Table.members (mem_filter.mp h).2.1).2.1,(mem_filter.mp h).2.2⟩
    have b : w.links x y = ∅ := eq_empty_of_forall_notMem fun _ h =>
      e (Table.members (mem_filter.mp h).2.1).1
    rw [b,card_empty,Nat.cast_zero]
    exact ⟨le_rfl,Real.rpow_nonneg s.pos.le _⟩
  have a := (s.const (by norm_num : (0:ℝ)≤1) (by norm_num)).sum l s
    (d:=entryExp+gap) (by norm_num [gap,entryExp]) le_rfl
  have u : w.matN x y ≤ 1+(w.links x y).card := by unfold matN; split <;> omega
  have bound := a.smaller (Nat.cast_nonneg (w.matN x y) : (0:ℝ)≤_) (by exact_mod_cast u)
  exact (bound.over s (w.bounds s).1).up s (by norm_num [entryExp,gap,beta])

theorem mat_rect (s : Scale A.card) (Y W : Finset (ZMod p))
    (hy : Cost A.card Y.card cutExp) (hw : Cost A.card W.card cutExp) :
    Cost A.card (∑ i ∈ Y, ∑ u ∈ W, w.mat i u) 0.499999991 := by
  have r := w.rectangle s Y W hy hw
  have e : (∑ i ∈ Y, ∑ u ∈ W, w.matN i u) ≤
      Y.card*W.card + ∑ i ∈ Y, ∑ u ∈ W, (w.links i u).card := by
    have bound := sum_le_sum (s:=Y) (f:=fun i => ∑ u ∈ W, w.matN i u)
      (g:=fun i => ∑ u ∈ W, (1+(w.links i u).card)) (fun i _ =>
        sum_le_sum (fun u _ => by unfold matN; split <;> omega))
    simpa [sum_add_distrib] using bound
  have u := (hy.prod hw s).sum r s (d:=rectExp+gap)
    (by norm_num [gap,rectExp,cutExp]) le_rfl
  have v := u.smaller (Nat.cast_nonneg (∑ i ∈ Y, ∑ u ∈ W, w.matN i u) : (0:ℝ) ≤ _)
    (by exact_mod_cast e)
  unfold mat
  simp only [← sum_div,← Nat.cast_sum]
  exact (v.over s (w.bounds s).1).up s (by norm_num [rectExp,gap,beta])

end Tab.Residual
end
#print axioms Tab.Residual.mat_rect

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)

/-- The two tails and the central rectangle all have strict slack, in n units. -/
theorem spread (s : Scale A.card) (x z : ZMod p) :
    ∑ i, ∑ j, w.mat x i * w.mat i j * w.mat j z ≤
      (A.card:ℝ)^(-0.5000000005:ℝ) := by
  let t := (A.card:ℝ)^cutExp
  have tpos : 0 < t := Real.rpow_pos_of_pos s.pos _
  have b : (2:ℝ) ≤ t := ((s.const (by norm_num) (by norm_num)).up s
    (by norm_num [gap,cutExp])).2
  have floor : t < (⌊t⌋₊:ℝ)+1 := Nat.lt_floor_add_one _
  have room : (9:ℝ) ≤ (⌊t⌋₊:ℝ)*(100/t) := by
    rw [← mul_div_assoc,le_div_iff₀ tpos]
    linarith
  have ok {Y : Finset (ZMod p)} (h : Y.card ≤ ⌊t⌋₊) : Cost A.card Y.card cutExp :=
    ⟨by positivity,(Nat.cast_le.mpr h).trans (Nat.floor_le tpos.le)⟩
  refine (Green27.Resolution.triple_bound w.mat x z 9 (100/t)
    ((A.card:ℝ)^(-0.49999999994:ℝ)) ((A.card:ℝ)^(0.499999991:ℝ))
    ⌊t⌋₊ w.mat_pos (fun i j => (w.mat_entry s i j).2) w.mat_row w.mat_col
    (by norm_num) (by positivity) (Real.rpow_nonneg s.pos.le _) room
    (fun X Y h k => (w.mat_rect s X Y (ok h) (ok k)).2)).trans ?_
  have d := (s.const (by norm_num : (0:ℝ) ≤ 100) (by norm_num)).over s
    (le_refl ((A.card:ℝ)^cutExp))
  have a := ((s.const (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).prod d s).prod
    (s.const (by norm_num : (0:ℝ) ≤ 9^2) (by norm_num)) s
  have c := ((s.npow (-0.49999999994)).times 2 s).prod (s.npow 0.499999991) s
  exact (a.sum c s (by norm_num [gap,cutExp]) (by norm_num [gap])).2

end Tab.Residual
end
#print axioms Tab.Residual.spread

end Green27.Sparse

end

/- 42. Green27.WalkTail -/
section

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab
open Field
def side (n : ℕ) := up n (1/2-beta/32)
def fee (n : ℕ) := rounds n * (5*side n) + 8
def badExp : ℝ := 1-beta/8

theorem side_bounds {n : ℕ} (s : Scale n) :
    0 < side n ∧ Cost n (fee n) (1/2-xi) ∧
    ∀ r : ℕ, Cost n r badExp → r+1 ≤ side n ^ 2 ∧
      r*23^(rounds n) < 8*24^(rounds n) := by
  obtain ⟨p,l,u⟩ := s.round (a:=1/2-beta/32) (by norm_num [beta])
  have a := (rounds_cost s).prod
    ((s.const (by norm_num : (0:ℝ) ≤ 5) (by norm_num)).prod u s) s
  refine ⟨p,?_,?_⟩
  · unfold fee side
    push_cast
    exact a.sum (s.const (by norm_num) (by norm_num)) s (by norm_num [gap,beta,xi])
      (by norm_num [gap,xi])
  intro r h
  have z := h.sum (s.const (by norm_num : (0:ℝ) ≤ 1) (by norm_num)) s
    (d:=(1/2-beta/32)*(2:ℕ)) (by norm_num [gap,beta,badExp]) (by norm_num [gap,beta])
  have t := z.2
  rw [Real.rpow_mul_natCast s.pos.le] at t
  have v := t.trans (pow_le_pow_left₀ (Real.rpow_nonneg s.pos.le _) l 2)
  have rle := (h.up s (show badExp ≤ 1 by norm_num [badExp,beta])).2
  rw [Real.rpow_one] at rle
  exact ⟨by exact_mod_cast v,lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (show r ≤ n by exact_mod_cast rle))
    ((round_drop s).trans_le (Nat.le_mul_of_pos_left _ (by norm_num)))⟩

theorem tau_radius {n : ℕ} (s : Scale n) :
    (1/(bins n:ℝ))*8^(rounds n) < 1/32 ∧ (1/(bins n:ℝ)) ≤ 1/32 := by
  have k : (0:ℝ) < n := s.pos
  have h : (1/(bins n:ℝ))*8^(rounds n) < 1/32 := by
    unfold bins
    push_cast
    field_simp
    linarith [s.lt]
  exact ⟨h, (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))).trans h.le⟩

namespace Residual
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def height := 20 * 32^w.j

theorem htpos : 0 < w.height := by unfold height; positivity

/-- The only required approximation on the good roots is at fixed precision.
All auxiliary marks may be fixed after the bad-root set is chosen. -/
theorem close (s : Scale A.card) (nus : NoUniqueSums A)
    (G : Finset (ZMod p)) (bad : Cost A.card (w.T.D \ G).card badExp)
    (tests : ∀ N : Finset (ZMod p), N.card ≤ fee A.card →
      ∃ t : Turn (ZMod p), t.Bounded ∧ t.Small w.M (1/(↑(w.height*bins A.card:ℕ):ℝ)) ∧
       t.Small G (1/32) ∧ t.Small N (1/(bins A.card:ℝ))) : False := by
  let τ : ℝ := 1/(bins A.card:ℝ)
  let R : Regime (ZMod p) :=
    ⟨fun t => t.Bounded ∧ t.Small w.M (1/(↑(w.height*bins A.card:ℕ):ℝ)) ∧
       t.Small G (1/32),fun _ a => a.1,τ,by unfold τ; positivity⟩
  have prec {z} (h : (emptyFrame (ZMod p)).Cheap w.M (32^w.j) z) :
      R.Fine ∅ τ z := by
    intro t ok _
    exact t.word ok.1 w.htpos (by have := bins_pos s; omega) ok.2.1
      ((plain h).raise (by unfold height; omega))
  let D := w.T.D \ G
  have state : R.State A ∅ D D τ := by
    refine ⟨Subset.rfl,?_,?_,fun _ hd hn => (hn hd).elim,le_rfl⟩
    · intro z hz
      obtain ⟨i,hi,e⟩ := w.boot.st.cover z hz
      by_cases g : i ∈ G
      · left
        intro t ok sm
        have u := t.tri ok.1 (z-i) i
        rw [sub_add_cancel] at u
        exact u.trans (by linarith only [prec e t ok sm,ok.2.2 i g,
          show τ ≤ 1/32 from (tau_radius s).2])
      exact Or.inr ⟨i,mem_sdiff.mpr ⟨hi,g⟩,prec e⟩
    intro d hd
    obtain ⟨z,hz,e⟩ := w.boot.st.supports _ (mem_sdiff.mp hd).1
    exact ⟨z,hz,prec e⟩
  obtain ⟨pos,_,bd⟩ := side_bounds s
  obtain ⟨cap,lim⟩ := bd _ bad
  refine state.finish nus pos (rounds A.card) cap lim (tau_radius s).1 ?_
  intro N b
  obtain ⟨t,std,a,c,d⟩ := tests N (by simpa [fee] using b)
  exact ⟨t,⟨std,a,c⟩,d⟩

end Residual
end Tab
end
#print axioms Tab.Residual.close

noncomputable section
namespace Tab.Residual
open Field
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)

theorem fee_bound (s : Scale A.card) {N : Finset (ZMod p)}
    (b : N.card ≤ fee A.card) :
    (w.M.card:ℝ)*Real.log (↑(w.height*bins A.card:ℕ):ℝ) +
      (N.card:ℝ)*Real.log (bins A.card) ≤ 2*Real.sqrt A.card := by
  have c := s.const (by norm_num : (0:ℝ) ≤ 1000) (by norm_num)
  have a : FineBounds A.card w.M.card 0 w.height 1 1000 :=
    by simpa [height] using w.boot.fine s (P:=∅) (by simp)
  have x := (c.prod (s.npow (1/2-alpha+beta)) s).smaller (Nat.cast_nonneg _) a.1
  have l := (c.prod (s.npow beta) s).smaller
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ w.height from w.htpos)))
    ((Real.log_le_iff_le_exp (by exact_mod_cast w.htpos)).mpr a.2.2.1)
  have y := (side_bounds s).2.1.smaller (Nat.cast_nonneg _) (Nat.cast_le.mpr b)
  have d := log_d_cost s
  have z := l.sum d s (d:=beta+2*gap) (by norm_num [beta,gap]) (by norm_num [beta,gap])
  have u := ((x.prod z s).up s (b:=1/2) (by norm_num [gap,beta,alpha])).2
  have v := ((y.prod d s).up s (b:=1/2) (by norm_num [gap,xi])).2
  rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast w.htpos.ne')
    (by exact_mod_cast (show bins A.card ≠ 0 by have := bins_pos s; omega)),
    Real.sqrt_eq_rpow]
  linarith only [u,v]

/-- If all roots are exceptional, no decoding or tree estimate is needed. -/
theorem many (s : Scale A.card) (nus : NoUniqueSums A)
    (large : (3+4*Real.log 128)*Real.sqrt A.card < Real.log p) :
    (A.card:ℝ)^(1-beta/2) < w.T.D.card := by
  by_contra! h
  have b : Cost A.card w.T.D.card (1-beta/2) := ⟨by positivity,h⟩
  apply w.close s nus ∅ (by simpa using b.up s (b:=badExp) (by norm_num [beta,badExp]))
  intro N hn
  have hd := bins_pos s
  have hp := w.htpos
  have room := w.fee_bound s hn
  obtain ⟨t,std,sm,sn,_,_⟩ := Field.price w.M N ∅ ∅
    (a:=w.height*bins A.card) (by nlinarith) hd
    (show 2 ≤ 2 by decide) (show 2 ≤ 2 by decide) (by
      simp only [card_empty,Nat.cast_zero,zero_mul,add_zero]
      refine room.trans_lt (lt_of_le_of_lt ?_ large)
      exact mul_le_mul_of_nonneg_right (by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 128)]) (Real.sqrt_nonneg _))
  exact ⟨t,std,sm,fun _ hz => (notMem_empty _ hz).elim,sn⟩
end Tab.Residual
end
#print axioms Tab.Residual.fee_bound
#print axioms Tab.Residual.many

end Green27.Sparse

end

/- 43. Green27.WalkSize -/
section

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)

def misses := ((w.T.D ×ˢ w.T.D) \ w.rows).card

/-- Retain the exact factor m when normalizing the number of missing rows. -/
theorem missing_sum (s : Scale A.card) :
    Cost A.card ((w.misses:ℝ)/w.massN) (1-0.99*beta) := by
  have h := w.T.pool_loss w.valid w.incl w.no
  have loss : (w.T.D \ w.I).card ≤ U A.card := by
    rw [w.keep]
    refine (card_le_card ?_).trans w.loss.le
    intro x hx
    by_contra no
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,no⟩)
  have u : Cost A.card (w.T.D \ w.I).card (1-beta) := by
    refine ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr loss).trans ?_⟩
    linarith [(u_bounds s).2.2,Real.rpow_nonneg s.pos.le (1-beta)]
  have v : Cost A.card (split A.card) (0.999999+gap) :=
    (s.round (a:=0.999999) (by norm_num)).2.2
  have b := (u.sum (s.const (by norm_num : (0:ℝ) ≤ 1) (by norm_num)) s
    (d:=1-beta+gap) le_rfl (by norm_num [beta,gap])).sum v s
    (d:=1-beta+2*gap) (by norm_num [beta,gap]) (by norm_num [beta,gap])
  have c := ((s.const (by norm_num : (0:ℝ) ≤ 10) (by norm_num)).prod b s).up s
    (b:=1-0.99*beta) (by norm_num [gap,beta])
  refine c.smaller (by positivity) ?_
  rw [div_le_iff₀ (by exact_mod_cast w.size_pos)]
  have k : w.misses ≤ 10*((w.T.D \ w.I).card+1+split A.card)*w.massN := by
    exact h.trans (by unfold massN; apply le_of_eq; ring)
  exact_mod_cast k

/-- The uniform-root loss is polynomially small on the remaining branch. -/
theorem missing_ratio (s : Scale A.card) (nus : NoUniqueSums A)
    (large : (3+4*Real.log 128)*Real.sqrt A.card < Real.log p) :
    Cost A.card ((w.misses:ℝ)/(w.massN:ℝ)^2) (-0.49*beta) := by
  rw [sq,← div_div]
  exact ((w.missing_sum s).over s (w.many s nus large).le).up s (by norm_num [beta])

end Tab.Residual
end
#print axioms Tab.Residual.missing_sum
#print axioms Tab.Residual.missing_ratio

end Green27.Sparse

end

/- 44. Green27.WalkOrient -/
section

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)

abbrev hot := w.T.hot w.I (light A.card)

/-- With no heavy incidence either matching works. Always continuing to
an output makes the partner negative and the other leaf positive. -/
def orient (i j : ZMod p) :=
  let t := w.T.f i j
  if w.hot i t.2 ∨ w.hot j t.1 then t.swap else t
def next (i j : ZMod p) := (w.orient i j).1
def leaf (i j : ZMod p) := (w.orient i j).2

theorem oriented (i j : ZMod p) : w.T.row i j (w.next i j) (w.leaf i j) := by
  unfold next leaf orient
  dsimp only
  split
  · exact Or.inr (Prod.eta _).symm
  exact Or.inl (Prod.eta _).symm

variable {i j : ZMod p}
theorem off (h : (i,j) ∈ w.rows) : ¬w.hot i (w.leaf i j) ∧ ¬w.hot j (w.next i j) := by
  have r : w.T.row i j (w.T.f i j).1 (w.T.f i j).2 := Or.inl (Prod.eta _).symm
  have k := Table.pool_rev h
  unfold next leaf orient
  dsimp only
  split
  · rename_i or
    change ¬w.hot i (w.T.f i j).1 ∧ ¬w.hot j (w.T.f i j).2
    rcases or with a|a
    · exact ⟨fun b => Table.no_double_out h r b a,fun b => Table.no_double_in h r.flip a b⟩
    exact ⟨fun b => Table.no_double_in h r b a,fun b => Table.no_double_out k r.rev a b⟩
  · rename_i n
    exact not_or.mp n

theorem labels (h : (i,j) ∈ w.rows) :
    i ∈ w.T.D ∧ j ∈ w.T.D ∧ w.next i j ∈ w.T.D ∧ w.leaf i j ∈ w.T.D := by
  obtain ⟨a,b,_⟩ := Table.members h
  exact ⟨w.incl a,w.incl b,(w.oriented i j).out (w.incl a) (w.incl b)⟩

theorem distinct (h : (i,j) ∈ w.rows) :
    j ≠ w.next i j ∧ j ≠ w.leaf i j ∧ w.next i j ≠ w.leaf i j := by
  have e := w.oriented i j
  refine ⟨Table.all_distinct w.valid w.keep h e.flip,Table.all_distinct w.valid w.keep h e,?_⟩
  have t := (Table.members h).2.2.2.2.2
  rcases e with a|a <;> rw [a] at t
  · exact t
  exact Ne.symm t

def err (i j : ZMod p) := i+j-(w.next i j+w.leaf i j)

theorem error (h : (i,j) ∈ w.rows) : Word w.M w.height (w.err i j) := by
  obtain ⟨a,b,_⟩ := w.labels h
  exact (plain ((w.oriented i j).cost w.valid a b)).raise (by unfold height; omega)

theorem substitute (i j : ZMod p) :
    i = w.next i j + (w.leaf i j - j) + w.err i j := by unfold err; abel

end Tab.Residual
end
#print axioms Tab.Residual.off
#print axioms Tab.Residual.distinct
#print axioms Tab.Residual.error

end Green27.Sparse

end

/- 45. Green27.WalkGraph -/
section

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def graph (z : ZMod p) :=
  w.rows.filter fun e => e.1=z ∨ w.next e.1 e.2=z
def tail (e : ZMod p × ZMod p) := w.leaf e.1 e.2
def ends (e : ZMod p × ZMod p) : Finset (ZMod p) := {e.2,w.tail e}

theorem graph_mem {z : ZMod p} {e} (h : e ∈ w.graph z) : e ∈ w.rows :=
  (mem_filter.mp h).1

theorem ends_mem {e} (h : e ∈ w.rows) : w.ends e ⊆ w.T.D := by
  obtain ⟨_,a,_,b⟩ := w.labels h
  exact insert_subset a (singleton_subset_iff.mpr b)

theorem graph_size (z : ZMod p) : (w.graph z).card ≤ 9*w.massN := by
  have a : (w.rows.filter fun e => e.1=z).card ≤ w.massN := by
    apply card_le_card_of_injOn Prod.snd
    · exact fun _ h => (w.labels (mem_filter.mp h).1).2.1
    intro x hx y hy e
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) e
  have b : (w.rows.filter fun e => w.next e.1 e.2=z).card ≤ w.massN*8 := by
    apply le_trans _ (w.T.incidence_cap z)
    apply card_le_card
    intro e he
    obtain ⟨r,eq⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(mem_filter.mp r).1,eq ▸ (w.oriented e.1 e.2).mem⟩
  unfold graph
  rw [filter_or]
  exact (card_union_le _ _).trans (by omega)

theorem global_degree (y : ZMod p) :
    (w.rows.filter fun e => y ∈ w.ends e).card ≤ 9*w.massN := by
  have a : (w.rows.filter fun e => e.2=y).card ≤ w.massN := by
    apply card_le_card_of_injOn Prod.fst
    · exact fun _ h => (w.labels (mem_filter.mp h).1).1
    intro x hx z hz e
    exact Prod.ext e ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm)
  have b : (w.rows.filter fun e => w.tail e=y).card ≤ w.massN*8 := by
    apply le_trans _ (w.T.incidence_cap y)
    apply card_le_card
    intro e he
    obtain ⟨r,eq⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(mem_filter.mp r).1,eq ▸ (w.oriented e.1 e.2).flip.mem⟩
  have sub : (w.rows.filter fun e => y ∈ w.ends e) ⊆
      (w.rows.filter fun e => e.2=y) ∪ (w.rows.filter fun e => w.tail e=y) := by
    intro e he
    obtain ⟨r,hit⟩ := mem_filter.mp he
    rw [mem_union]
    rcases mem_insert.mp hit with k|k
    · exact Or.inl (mem_filter.mpr ⟨r,k.symm⟩)
    exact Or.inr (mem_filter.mpr ⟨r,(mem_singleton.mp k).symm⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (by omega))

theorem global_pair (s : Scale A.card) (j y : ZMod p) :
    Cost A.card (w.rows.filter fun e => e.2=j ∧ w.tail e=y).card entryExp := by
  by_cases hj : j ∈ w.I
  · refine (w.entry s hj y).smaller (by positivity) (Nat.cast_le.mpr ?_)
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨x,k⟩ h
      obtain ⟨r,e,l⟩ := mem_filter.mp h
      change k = j at e
      subst k
      exact mem_filter.mpr ⟨(Table.members r).1,l ▸ (w.oriented x j).rev.flip.mem⟩
    intro x hx z hz e
    exact Prod.ext e ((mem_filter.mp hx).2.1.trans (mem_filter.mp hz).2.1.symm)
  have e : (w.rows.filter fun e => e.2=j ∧ w.tail e=y) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x h
    obtain ⟨r,k,_⟩ := mem_filter.mp h
    exact hj (k ▸ (Table.members r).2.1)
  rw [e,card_empty,Nat.cast_zero]
  exact ⟨le_rfl,Real.rpow_nonneg s.pos.le _⟩

theorem graph_pair (z j y : ZMod p) :
    ((w.graph z).filter fun e => e.2=j ∧ w.tail e=y).card ≤ 9 := by
  let E := (w.T.D ×ˢ w.T.D).filter fun e => w.T.row e.1 e.2 z y
  have sub : ((w.graph z).filter fun e => e.2=j ∧ w.tail e=y) ⊆ {(z,j)} ∪ E := by
    intro e h
    obtain ⟨g,a,b⟩ := mem_filter.mp h
    obtain ⟨r,c|c⟩ := mem_filter.mp g
    · exact mem_union_left _ (mem_singleton.mpr (Prod.ext c a))
    refine mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp r).1,?_⟩)
    rw [← c,← b]
    exact w.oriented _ _
  have b : E.card ≤ 8 := w.T.out_cap _ _
  exact (card_le_card sub).trans ((card_union_le _ _).trans (by rw [card_singleton]; omega))

end Tab.Residual
end
#print axioms Tab.Residual.global_pair
#print axioms Tab.Residual.graph_pair

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
theorem cold (z y : ZMod p) :
    ((w.links z y).filter fun _ => ¬w.hot z y).card ≤ light A.card := by
  by_cases h : w.hot z y
  · simp [h]
  refine le_trans (card_filter_le _ _) (le_trans (card_le_card ?_) (le_of_not_ge h))
  intro j hj
  obtain ⟨_,a,b⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨(Table.members a).2.1,b⟩

def deg (n : ℕ) := 9+2*light n

theorem degree (z y : ZMod p) :
    ((w.graph z).filter fun e => y ∈ w.ends e).card ≤ deg A.card := by
  let X := (w.T.D ×ˢ w.T.D).filter fun e => w.T.row e.1 e.2 z y
  let U := ((w.links z y).filter fun _ => ¬w.hot z y).image (fun k => (z,k))
  let V := ((w.links y z).filter fun _ => ¬w.hot y z).image (fun k => (k,y))
  have b : X.card ≤ 8 := w.T.out_cap _ _
  have u : U.card ≤ light A.card := card_image_le.trans (w.cold _ _)
  have v : V.card ≤ light A.card := card_image_le.trans (w.cold _ _)
  have sub : ((w.graph z).filter fun e => y ∈ w.ends e) ⊆ ({(z,y)} ∪ X) ∪ (U ∪ V) := by
    rintro ⟨i,j⟩ h
    obtain ⟨g,t⟩ := mem_filter.mp h
    obtain ⟨r,k⟩ := mem_filter.mp g
    change i=z ∨ w.next i j=z at k
    change y ∈ ({j,w.leaf i j} : Finset (ZMod p)) at t
    rw [mem_insert,mem_singleton] at t
    obtain ⟨a,c⟩ := w.off r
    obtain ⟨hi,hj,_⟩ := w.labels r
    rcases k with rfl|rfl <;> rcases t with rfl|rfl
    · exact mem_union_left _ (mem_union_left _ (mem_singleton_self _))
    · refine mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨j,?_,rfl⟩))
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hj,r,(w.oriented _ _).flip.mem⟩,a⟩
    · refine mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨i,?_,rfl⟩))
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hi,Table.pool_rev r,(w.oriented _ _).rev.mem⟩,c⟩
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
        ⟨(mem_filter.mp r).1,w.oriented _ _⟩))
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)).trans
  rw [card_singleton]
  unfold deg; omega

theorem degree_cost (s : Scale A.card) : Cost A.card (deg A.card) 0.49999991 := by
  unfold deg
  push_cast
  have l := (s.const (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).prod (lowL s) s
  exact (s.const (by norm_num) (by norm_num)).sum l s (by norm_num [gap]) (by norm_num [gap])

end Tab.Residual
end
#print axioms Tab.Residual.degree

end Green27.Sparse

end

/- 46. Green27.WalkEdges -/
section

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def near (z y : ZMod p) :=
  ((w.graph z).filter fun e => y ∈ w.ends e).biUnion w.ends

theorem near_size (z y : ZMod p) : (w.near z y).card ≤ deg A.card * 2 := by
  refine (card_biUnion_le_card_mul _ _ 2 (fun e _ => card_le_two)).trans
    (Nat.mul_le_mul_right _ (w.degree z y))

theorem neighbor {z y x : ZMod p} {e} (g : e ∈ w.graph z)
    (hy : y ∈ w.ends e) (hx : x ∈ w.ends e) : x ∈ w.near z y :=
  mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨g,hy⟩,hx⟩

def span (z : ZMod p) (S : Finset (ZMod p)) :=
  ((w.graph z).filter fun e => e.2 ∈ S ∧ w.tail e ∈ S).card

def mimic (z : ZMod p) (e : ZMod p × ZMod p) : Prop :=
  ∃ b ∈ w.graph z, e.2=b.2 ∧ w.tail e=w.tail b

theorem outside {z : ZMod p} (hz : z ∉ w.T.D) : w.graph z = ∅ := by
  apply eq_empty_of_forall_notMem
  intro e h
  obtain ⟨r,a⟩ := mem_filter.mp h
  obtain ⟨u,_,v,_⟩ := w.labels r
  rcases a with k|k
  · exact hz (k ▸ u)
  exact hz (k ▸ v)

theorem span_out {z : ZMod p} (hz : z ∉ w.T.D) (S : Finset (ZMod p)) :
    w.span z S = 0 := by simp [span,w.outside hz]

theorem cap_touch (z : ZMod p) (Y : Finset (ZMod p)) :
    ((w.graph z).filter fun e => ¬Disjoint (w.ends e) Y).card ≤ Y.card * deg A.card := by
  let f := fun y => (w.graph z).filter (fun e => y ∈ w.ends e)
  apply le_trans _ (card_biUnion_le_card_mul Y f _ (fun y _ => w.degree _ _))
  apply card_le_card
  intro e h
  obtain ⟨g,c⟩ := mem_filter.mp h
  obtain ⟨y,a,b⟩ := not_disjoint_iff.mp c
  exact mem_biUnion.mpr ⟨y,b,mem_filter.mpr ⟨g,a⟩⟩

theorem global_touch (Y : Finset (ZMod p)) :
    (w.rows.filter fun e => ¬Disjoint (w.ends e) Y).card ≤ Y.card * (9*w.massN) := by
  let f := fun y => w.rows.filter (fun e => y ∈ w.ends e)
  apply le_trans _ (card_biUnion_le_card_mul Y f _ (fun y _ => w.global_degree _))
  apply card_le_card
  intro e h
  obtain ⟨g,c⟩ := mem_filter.mp h
  obtain ⟨y,a,b⟩ := not_disjoint_iff.mp c
  exact mem_biUnion.mpr ⟨y,b,mem_filter.mpr ⟨g,a⟩⟩

end Tab.Residual
end
#print axioms Tab.Residual.cap_touch

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
theorem pair_sum {ι : Type*} (s : Scale A.card) (B : Finset ι)
    (a b : ι → ZMod p) {H : ZMod p × ZMod p → Prop} [DecidablePred H]
    (h : ∀ e ∈ w.rows, H e → ∃ u ∈ B, e.2=a u ∧ w.tail e=b u) :
    ((w.rows.filter H).card:ℝ) ≤ B.card*(A.card:ℝ)^entryExp := by
  let f := fun i => w.rows.filter (fun e => e.2=a i ∧ w.tail e=b i)
  have sub : w.rows.filter H ⊆ B.biUnion f := by
    intro e he
    obtain ⟨r,d⟩ := mem_filter.mp he
    obtain ⟨u,k,l⟩ := h _ r d
    exact mem_biUnion.mpr ⟨u,k,mem_filter.mpr ⟨r,l⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul B (fun u => ((f u).card : ℝ))
    ((A.card:ℝ)^entryExp) (fun u _ => (w.global_pair s (a u) (b u)).2)

theorem mimic_count (s : Scale A.card) (z : ZMod p) :
    ((w.rows.filter (w.mimic z)).card : ℝ) ≤ (9*w.massN:ℝ)*(A.card:ℝ)^entryExp := by
  refine (w.pair_sum (H:=w.mimic z) s (w.graph z) Prod.snd w.tail (fun _ _ h => h)).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast w.graph_size z)
    (Real.rpow_nonneg s.pos.le _)

theorem global_span (s : Scale A.card) (Y : Finset (ZMod p)) :
    ((w.rows.filter fun e => e.2 ∈ Y ∧ w.tail e ∈ Y).card:ℝ) ≤
      (Y.card:ℝ)^2*(A.card:ℝ)^entryExp := by
  have k : (↑(Y ×ˢ Y).card:ℝ) = (Y.card:ℝ)^2 := by rw [card_product,Nat.cast_mul,sq]
  rw [← k]
  exact w.pair_sum s _ Prod.fst Prod.snd (fun e _ h =>
    ⟨(e.2,w.tail e),mem_product.mpr h,rfl,rfl⟩)

def users (i : ZMod p) := w.T.D.filter fun j => (i,j) ∈ w.rows

theorem user {i j : ZMod p} : j ∈ w.users i ↔ (i,j) ∈ w.rows :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(w.labels h).2.1,h⟩⟩

theorem row_touch (x : ZMod p) (Y : Finset (ZMod p)) :
    ((w.users x).filter fun j => ¬Disjoint (w.ends (x,j)) Y).card ≤ Y.card*deg A.card := by
  refine le_trans ?_ (w.cap_touch x Y)
  apply card_le_card_of_injOn (Prod.mk x)
  · intro j h
    obtain ⟨u,k⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨w.user.mp u,Or.inl rfl⟩,k⟩
  intro j _ k _ e
  exact congrArg Prod.snd e

end Tab.Residual
end
#print axioms Tab.Residual.mimic_count
#print axioms Tab.Residual.global_span
#print axioms Tab.Residual.row_touch

end Green27.Sparse

end

/- 47. Green27.WalkKernel -/
section

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def draw (x : ZMod p) (f : ZMod p → ℝ) := (∑ j ∈ w.users x, f j)/(w.massN:ℝ)
def move (f : ZMod p → ℝ) (x : ZMod p) := w.draw x fun j => f (w.next x j)
def full (f : ZMod p → ℝ) (x : ZMod p) :=
  w.draw x fun j => f (w.next x j) + f (w.leaf x j) + f j
def major (f : ZMod p → ℝ) (x : ZMod p) := ∑ y, w.mat x y * f y

theorem draw_mono {x : ZMod p} {f g : ZMod p → ℝ}
    (h : ∀ j, (x,j) ∈ w.rows → f j ≤ g j) :
    w.draw x f ≤ w.draw x g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun j m => h j (w.user.mp m))) (by positivity)

theorem draw_pos {x : ZMod p} {f : ZMod p → ℝ} (h : ∀ j, (x,j) ∈ w.rows → 0 ≤ f j) :
    0 ≤ w.draw x f :=
  div_nonneg (sum_nonneg (fun j m => h j (w.user.mp m))) (by positivity)

theorem draw_add (x) (f g : ZMod p → ℝ) :
    w.draw x (fun j => f j+g j) = w.draw x f + w.draw x g := by
  simp only [draw,sum_add_distrib,add_div]

theorem draw_mul (x) (c : ℝ) (f : ZMod p → ℝ) :
    w.draw x (fun j => c*f j) = c*w.draw x f := by
  simp only [draw,← mul_sum,mul_div_assoc]

theorem draw_sub (x) (f g : ZMod p → ℝ) :
    w.draw x (fun j => f j-g j) = w.draw x f - w.draw x g := by
  simp only [draw,sum_sub_distrib,sub_div]

theorem draw_const (x) (c : ℝ) :
    w.draw x (fun _ => c) = (w.users x).card/(w.massN:ℝ)*c := by
  simp only [draw,sum_const,nsmul_eq_mul,div_mul_eq_mul_div]

theorem draw_one (x) : w.draw x (fun _ => 1) ≤ 1 := by
  rw [draw_const,mul_one,div_le_iff₀ (by exact_mod_cast w.size_pos),one_mul]
  exact Nat.cast_le.mpr (card_filter_le _ _)

theorem draw_le {x} {f : ZMod p → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j, (x,j) ∈ w.rows → f j ≤ c) : w.draw x f ≤ c := by
  refine (w.draw_mono (g:=fun _ => c) h).trans ?_
  have a := w.draw_one x
  rw [draw_const,mul_one] at a
  rw [draw_const]
  exact mul_le_of_le_one_left hc a

theorem major_mono {f g : ZMod p → ℝ} (h : ∀ y, f y ≤ g y) (x : ZMod p) :
    w.major f x ≤ w.major g x :=
  sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (h y) (w.mat_pos x y))

theorem major_pos {f : ZMod p → ℝ} (h : ∀ y, 0 ≤ f y) (x : ZMod p) :
    0 ≤ w.major f x :=
  sum_nonneg (fun y _ => mul_nonneg (w.mat_pos x y) (h y))

theorem move_pos {f : ZMod p → ℝ} (h : ∀ y, 0 ≤ f y) (x : ZMod p) :
    0 ≤ w.move f x := w.draw_pos (fun _ _ => h _)

theorem move_full {f : ZMod p → ℝ} (h : ∀ y, 0 ≤ f y) (x : ZMod p) :
    w.move f x ≤ w.full f x := w.draw_mono fun _ _ =>
    (le_add_of_nonneg_right (h _)).trans (le_add_of_nonneg_right (h _))

theorem has_iff (x j y : ZMod p) :
    w.T.has x j y ↔ w.next x j=y ∨ w.leaf x j=y := by
  have h := w.oriented x j
  unfold Table.has
  rcases h with e|e <;> rw [e]
  exact or_comm

end Tab.Residual
end
#print axioms Tab.Residual.draw_one

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
theorem link_sum (f : ZMod p → ℝ) (x) :
    ∑ y, ((w.links x y).card:ℝ)*f y =
    ∑ j ∈ w.users x, (f (w.next x j)+f (w.leaf x j)) := by
  have a (y) : ((w.links x y).card:ℝ)*f y =
      ∑ j ∈ w.users x, if w.next x j=y ∨ w.leaf x j=y then f y else 0 := by
    have k : ((w.users x).filter (fun j => w.next x j=y ∨ w.leaf x j=y)) = w.links x y := by
      ext j
      simp only [links,Table.linkSet,users,mem_filter,rows,w.has_iff,and_assoc]
    rw [← sum_filter,k,sum_const,nsmul_eq_mul]
  simp_rw [a]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have ne := (w.distinct (w.user.mp hj)).2.2
  have seteq : univ.filter (fun y => w.next x j=y ∨ w.leaf x j=y) =
      {w.next x j,w.leaf x j} := by ext; simp [eq_comm]
  rw [← sum_filter,seteq,sum_pair ne]

theorem full_major {f : ZMod p → ℝ} (h : ∀ y, 0 ≤ f y) (x : ZMod p) :
    w.full f x ≤ w.major f x := by
  have e : w.users x ⊆ univ.filter (fun y => x ∈ w.T.D ∧ y ∈ w.T.D) := by
    intro j hj
    have a := w.labels (w.user.mp hj)
    exact mem_filter.mpr ⟨mem_univ _,a.1,a.2.1⟩
  have b := sum_le_sum_of_subset_of_nonneg (f:=f) e (fun i _ _ => h i)
  unfold major mat matN full draw
  simp only [div_mul_eq_mul_div,← sum_div,Nat.cast_add,add_mul,sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [w.link_sum,sum_add_distrib,add_comm]
  refine add_le_add ?_ le_rfl
  simpa only [sum_filter,apply_ite (Nat.cast : ℕ → ℝ),Nat.cast_one,Nat.cast_zero,ite_mul,
    one_mul,zero_mul] using b

theorem move_major {f : ZMod p → ℝ} (h : ∀ y, 0 ≤ f y) (x : ZMod p) :
    w.move f x ≤ w.major f x := (w.move_full h x).trans (w.full_major h x)

theorem major_smooth (s : Scale A.card) {f : ZMod p → ℝ}
    (h : ∀ y, 0 ≤ f y) (x : ZMod p) :
    w.major (w.major (w.major f)) x ≤ (A.card:ℝ)^(-0.5000000005:ℝ) * ∑ y, f y := by
  have e : w.major (w.major (w.major f)) x =
      ∑ y, (∑ i, ∑ j, w.mat x i*w.mat i j*w.mat j y)*f y := by
    unfold major
    simp only [mul_sum,sum_mul,mul_assoc]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  rw [e,mul_sum]
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (w.spread s x y) (h y)

theorem move_smooth (s : Scale A.card) {f : ZMod p → ℝ}
    (h : ∀ y, 0 ≤ f y) (x : ZMod p) :
    w.move (w.move (w.move f)) x ≤ (A.card:ℝ)^(-0.5000000005:ℝ) * ∑ y, f y := by
  refine (w.move_major (w.move_pos (w.move_pos h)) x).trans ?_
  refine (w.major_mono (fun y => (w.move_major (w.move_pos h) y).trans
    (w.major_mono (w.move_major h) y)) x).trans (w.major_smooth s h x)

theorem major_total {f : ZMod p → ℝ} (h : ∀ y, 0 ≤ f y) :
    ∑ x, w.major f x ≤ 9 * ∑ y, f y := by
  unfold major
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun y _ => by
    rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (w.mat_col y) (h y)

end Tab.Residual
end
#print axioms Tab.Residual.full_major
#print axioms Tab.Residual.major_smooth
#print axioms Tab.Residual.move_smooth

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
theorem row_sum (f : ZMod p × ZMod p → ℝ) :
    (∑ x, w.draw x fun j => f (x,j)) = (∑ e ∈ w.rows, f e)/(w.massN:ℝ) := by
  have eq : w.rows = (univ ×ˢ w.T.D).filter (fun e => e ∈ w.rows) := by
    ext e
    exact ⟨fun h => mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,(w.labels h).2.1⟩,h⟩,
      fun h => (mem_filter.mp h).2⟩
  unfold draw users
  rw [← sum_div]
  congr 1
  conv_rhs => rw [eq,sum_filter,sum_product]
  simp only [sum_filter]

def lossAt (x : ZMod p) := (if x ∈ w.T.D then (1:ℝ) else 0) - w.draw x (fun _ => 1)

theorem draw_out {x : ZMod p} (hx : x ∉ w.T.D) (f : ZMod p → ℝ) : w.draw x f = 0 := by
  have e : w.users x = ∅ := eq_empty_of_forall_notMem (fun _ h => hx (w.labels (w.user.mp h)).1)
  simp [draw,e]

theorem loss_pos (x) : 0 ≤ w.lossAt x := by
  unfold lossAt
  split
  · exact sub_nonneg.mpr (w.draw_one x)
  · rename_i n
    rw [w.draw_out n,sub_zero]

theorem loss_sum : ∑ x, w.lossAt x = (w.misses:ℝ)/w.massN := by
  have incl : w.rows ⊆ w.T.D ×ˢ w.T.D := filter_subset _ _
  have a : (w.misses:ℝ) = (w.massN:ℝ)*w.massN-w.rows.card := by
    unfold misses
    rw [card_sdiff_of_subset incl,Nat.cast_sub (card_le_card incl),card_product,Nat.cast_mul]
  unfold lossAt
  rw [sum_sub_distrib,w.row_sum (fun _ => 1),sum_ite_mem]
  simp only [univ_inter,sum_const,nsmul_eq_mul,mul_one,a]
  change (w.massN:ℝ) - _ = _
  have pp := w.size_pos
  field_simp

theorem row_event (x : ZMod p) (H : ZMod p → Prop) [DecidablePred H] :
    w.draw x (fun j => if H j then 1 else 0) =
      ((w.users x).filter H).card/(w.massN:ℝ) := by
  simp [draw,← sum_filter]

end Tab.Residual
end
#print axioms Tab.Residual.loss_sum

end Green27.Sparse

end

/- 48. Green27.WalkLocal -/
section

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def stepExp : ℝ := -0.0000000004
def thinExp : ℝ := 0.000000001
def tiny (n : ℕ) := (n:ℝ)^stepExp
def nearSet (z : ZMod p) (Y : Finset (ZMod p)) := Y.biUnion (w.near z)

theorem nearSet_bound (z : ZMod p) (Y : Finset (ZMod p)) :
    (w.nearSet z Y).card ≤ Y.card * (deg A.card*2) :=
  card_biUnion_le_card_mul _ _ _ (fun _ _ => w.near_size z _)

theorem hit_near (s : Scale A.card) (x z : ZMod p) {Y : Finset (ZMod p)}
    (c : Cost A.card Y.card thinExp) :
    w.draw x (fun j => if ¬Disjoint (w.ends (x,j)) (w.nearSet z Y) then 1 else 0) ≤
      tiny A.card := by
  rw [w.row_event]
  have d := degree_cost s
  have two := s.const (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have h := (c.prod (d.prod two s) s).prod d s
  have b := (w.row_touch x (w.nearSet z Y)).trans (Nat.mul_le_mul_right _
    (w.nearSet_bound z Y))
  have q := h.smaller (Nat.cast_nonneg _ : (0:ℝ) ≤ _) (by exact_mod_cast b)
  exact ((q.over s (w.bounds s).1).up s (b:=stepExp)
    (by norm_num [gap,beta,thinExp,stepExp])).2

theorem hit_one (s : Scale A.card) (x z y : ZMod p) :
    w.draw x (fun j => if ¬Disjoint (w.ends (x,j)) (w.near z y) then 1 else 0) ≤
      tiny A.card := by
  have e : Cost A.card ({y} : Finset (ZMod p)).card thinExp := by
    rw [card_singleton,Nat.cast_one]
    exact ⟨by norm_num,Real.one_le_rpow s.lt.le (by norm_num [thinExp])⟩
  simpa only [nearSet,singleton_biUnion] using w.hit_near s x z e

def echo (z x : ZMod p) :=
  w.draw x (fun j => if w.mimic z (x,j) then 1 else 0)

theorem echo_pos (z x : ZMod p) : 0 ≤ w.echo z x :=
  w.draw_pos (fun _ _ => by split <;> norm_num)

theorem echo_le (z x : ZMod p) : w.echo z x ≤ 1 :=
  w.draw_le (by norm_num) (fun _ _ => by split <;> norm_num)

theorem echo_bound (s : Scale A.card) (x z : ZMod p) :
    w.move (w.move (w.move (w.echo z))) x ≤ tiny A.card := by
  apply (w.move_smooth s (w.echo_pos z) x).trans
  have e : ∑ y, w.echo z y ≤ 9*(A.card:ℝ)^entryExp := by
    unfold echo
    rw [w.row_sum (fun e => if w.mimic z e then 1 else 0),
      ← sum_filter,sum_const,nsmul_eq_mul,mul_one,
      div_le_iff₀ (by exact_mod_cast w.size_pos)]
    refine (w.mimic_count s z).trans (le_of_eq ?_)
    ring
  refine (mul_le_mul_of_nonneg_left e (Real.rpow_nonneg s.pos.le _)).trans ?_
  have c := (s.const (by norm_num : (0:ℝ) ≤ 9) (by norm_num)).prod (s.npow entryExp) s
  exact (((s.npow (-0.5000000005)).prod c s).up s (b:=stepExp)
    (by norm_num [entryExp,gap,stepExp])).2

end Tab.Residual
end
#print axioms Tab.Residual.hit_near
#print axioms Tab.Residual.echo_bound

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def clash (Y : Finset (ZMod p)) (x j : ZMod p) :=
  ¬Disjoint (w.ends (x,j)) Y ∨ w.next x j ∈ Y

theorem collision (s : Scale A.card) (x : ZMod p) {Y : Finset (ZMod p)}
    (c : Cost A.card Y.card thinExp) :
    w.draw x (fun j => if w.clash Y x j then 1 else 0) ≤ tiny A.card := by
  let f := fun y : ZMod p => if y ∈ Y then (1:ℝ) else 0
  have pos (y) : 0 ≤ f y := by unfold f; split <;> norm_num
  have a : w.draw x (fun j => if w.clash Y x j then 1 else 0) ≤ w.full f x := by
    apply w.draw_mono
    intro j _
    by_cases h : w.clash Y x j
    · rw [if_pos h]
      have h₀ := pos (w.leaf x j)
      have h₁ := pos (w.next x j)
      have h₂ := pos j
      rcases h with u|v
      · obtain ⟨y,m,k⟩ := not_disjoint_iff.mp u
        change y ∈ ({j,w.leaf x j} : Finset (ZMod p)) at m
        rw [mem_insert,mem_singleton] at m
        rcases m with rfl|rfl <;> linarith [show f _ = 1 from if_pos k]
      linarith [show f _ = 1 from if_pos v]
    rw [if_neg h]
    exact add_nonneg (add_nonneg (pos _) (pos _)) (pos _)
  refine a.trans ((w.full_major pos x).trans ?_)
  unfold major f
  simp only [mul_ite,mul_one,mul_zero,sum_ite_mem,univ_inter]
  have b := sum_le_card_nsmul Y (w.mat x) _ (fun y _ => (w.mat_entry s x y).2)
  rw [nsmul_eq_mul] at b
  exact b.trans ((c.prod (s.npow _) s).up s (b:=stepExp)
    (by norm_num [stepExp,thinExp])).2

end Tab.Residual
end
#print axioms Tab.Residual.collision

end Green27.Sparse

end

/- 49. Green27.WalkCharge -/
section

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def swapHit (z : ZMod p) (e : ZMod p × ZMod p) : Prop :=
  ∃ b ∈ w.graph z, e.2=w.tail b ∧ w.tail e=b.2

def both (z x : ZMod p) :=
  w.echo z x + w.draw x (fun j => if w.swapHit z (x,j) then 1 else 0)

theorem both_pos (z x : ZMod p) : 0 ≤ w.both z x :=
  add_nonneg (w.echo_pos _ _) (w.draw_pos (fun _ _ => by split <;> norm_num))

theorem both_cap (z x : ZMod p) : w.both z x ≤ 2 := by
  refine (add_le_add (w.echo_le _ _) (w.draw_le (c:=1) (by norm_num) ?_)).trans (by norm_num)
  intro _ _; split <;> norm_num

theorem both_rare (s : Scale A.card) (z x : ZMod p) :
    w.move (w.move (w.move (w.both z))) x ≤ tiny A.card := by
  apply (w.move_smooth s (w.both_pos z) x).trans
  have k : ((w.rows.filter (w.swapHit z)).card:ℝ) ≤ 9*w.massN*(A.card:ℝ)^entryExp := by
    refine (w.pair_sum (H:=w.swapHit z) s (w.graph z) w.tail Prod.snd (fun _ _ h => h)).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast w.graph_size z)
      (Real.rpow_nonneg s.pos.le _)
  have e : ∑ y, w.both z y ≤ 18*(A.card:ℝ)^entryExp := by
    unfold both echo
    rw [sum_add_distrib,w.row_sum (fun e => if w.mimic z e then 1 else 0),
      w.row_sum (fun e => if w.swapHit z e then 1 else 0),← add_div,
      ← sum_filter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
      mul_one,mul_one,div_le_iff₀ (by exact_mod_cast w.size_pos)]
    linarith only [w.mimic_count s z,k]
  refine (mul_le_mul_of_nonneg_left e (Real.rpow_nonneg s.pos.le _)).trans ?_
  have c := (s.const (by norm_num : (0:ℝ) ≤ 18) (by norm_num)).prod (s.npow entryExp) s
  exact (((s.npow (-0.5000000005)).prod c s).up s (b:=stepExp)
    (by norm_num [entryExp,gap,stepExp])).2

def charge (S : Finset (ZMod p)) (z y x j : ZMod p) : Prop :=
  (¬Disjoint (w.ends (x,j)) (w.near z y)) ∨
  (¬Disjoint (w.ends (x,j)) (w.nearSet z S)) ∨
  w.mimic z (x,j) ∨ w.swapHit z (x,j)

theorem charge_cost (s : Scale A.card) (z y x : ZMod p) {S : Finset (ZMod p)}
    (c : Cost A.card S.card thinExp) :
    w.draw x (fun j => if w.charge S z y x j then 1 else 0) ≤
      2*tiny A.card + w.both z x := by
  rw [two_mul]
  refine le_trans ?_ (add_le_add (add_le_add (w.hit_one s x z y) (w.hit_near s x z c)) le_rfl)
  unfold both echo
  simp only [← draw_add]
  apply w.draw_mono
  intro j _
  unfold charge
  split_ifs <;> norm_num <;> tauto

end Tab.Residual
end
#print axioms Tab.Residual.both_rare
#print axioms Tab.Residual.charge_cost

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
theorem unchanged {S : Finset (ZMod p)} {z y x j : ZMod p}
    (h : ¬w.charge S z y x j) :
    w.span z (S ∪ w.ends (x,j)) ≤ w.span z S := by
  unfold span
  apply card_le_card
  intro e he
  obtain ⟨g,a,b⟩ := mem_filter.mp he
  have ne : e.2 ≠ w.tail e := (w.distinct (w.graph_mem g)).2.1
  have left : e.2 ∈ w.ends e := mem_insert_self _ _
  have right : w.tail e ∈ w.ends e := mem_insert_of_mem (mem_singleton_self _)
  refine mem_filter.mpr ⟨g,?_⟩
  rcases mem_union.mp a with a|a <;> rcases mem_union.mp b with b|b
  · exact ⟨a,b⟩
  · exact (h (Or.inr (Or.inl (not_disjoint_iff.mpr
      ⟨_,b,mem_biUnion.mpr ⟨_,a,w.neighbor g left right⟩⟩)))).elim
  · exact (h (Or.inr (Or.inl (not_disjoint_iff.mpr
      ⟨_,a,mem_biUnion.mpr ⟨_,b,w.neighbor g right left⟩⟩)))).elim
  · change e.2 ∈ ({j,w.leaf x j} : Finset (ZMod p)) at a
    change w.tail e ∈ ({j,w.leaf x j} : Finset (ZMod p)) at b
    rw [mem_insert,mem_singleton] at a b
    exfalso
    apply h
    right; right
    rcases a with a|a <;> rcases b with b|b
    · exact (ne (a.trans b.symm)).elim
    · exact Or.inl ⟨e,g,a.symm,b.symm⟩
    · exact Or.inr ⟨e,g,b.symm,a.symm⟩
    exact (ne (a.trans b.symm)).elim

theorem span_step (z y : ZMod p) (S : Finset (ZMod p)) :
    w.span z (insert y S) ≤ w.span z S + (S ∩ w.near z y).card * 18 := by
  let f := fun t => ((w.graph z).filter fun e => e.2=y ∧ w.tail e=t) ∪
                    ((w.graph z).filter fun e => e.2=t ∧ w.tail e=y)
  have b (t) : (f t).card ≤ 18 :=
    (card_union_le _ _).trans (Nat.add_le_add (w.graph_pair _ _ _) (w.graph_pair _ _ _))
  let U := S ∩ w.near z y
  let O := (w.graph z).filter fun e => e.2 ∈ S ∧ w.tail e ∈ S
  unfold span
  refine le_trans (card_le_card (t:=O ∪ U.biUnion f) ?_)
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le_card_mul U f _
      (fun t _ => b t)) _))
  intro e he
  obtain ⟨g,a,c⟩ := mem_filter.mp he
  have ne : e.2 ≠ w.tail e := (w.distinct (w.graph_mem g)).2.1
  have left : e.2 ∈ w.ends e := mem_insert_self _ _
  have right : w.tail e ∈ w.ends e := mem_insert_of_mem (mem_singleton_self _)
  rcases mem_insert.mp a with rfl|aa <;> rcases mem_insert.mp c with k|cc
  · exact (ne k.symm).elim
  · exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_inter.mpr
      ⟨cc,w.neighbor g left right⟩,mem_union_left _ (mem_filter.mpr ⟨g,rfl,rfl⟩)⟩)
  · subst y
    exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_inter.mpr
      ⟨aa,w.neighbor g right left⟩,mem_union_right _ (mem_filter.mpr ⟨g,rfl,rfl⟩)⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨g,aa,cc⟩)

end Tab.Residual
end
#print axioms Tab.Residual.unchanged
#print axioms Tab.Residual.span_step

end Green27.Sparse

end

/- 50. Green27.WalkLedger -/
section

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def cap : ℕ := 100000000000
def edgeCap : ℕ := 100*cap*cap

structure Page (G : Type*) where
  S : Finset G
  neg : Finset G
  count : G → G → ℕ

def blank : Page (ZMod p) := ⟨∅,∅,fun _ _ => 0⟩
def sig (b : Bool) (x : ZMod p) : ZMod p := if b then -x else x
def signedInsert (b : Bool) (y : ZMod p) (N : Finset (ZMod p)) :=
  if b then insert y N else N

def ink (a : Page (ZMod p)) (b : Bool) (x j : ZMod p) : Page (ZMod p) :=
  ⟨a.S ∪ w.ends (x,j),
   signedInsert (!b) j (signedInsert b (w.leaf x j) a.neg),
   fun z y => a.count z y + if w.charge a.S z y x j then 1 else 0⟩

def stamp (a : Page (ZMod p)) (b : Bool) (x : ZMod p) : Page (ZMod p) :=
  ⟨insert x a.S, signedInsert b x a.neg, fun z y => a.count z y + 1⟩

def limited (a : Page (ZMod p)) := ∀ z ∈ w.T.D, ∀ y ∈ w.T.D, a.count z y ≤ cap

def tracks (a : Page (ZMod p)) :=
  ∀ z ∈ w.T.D, ∀ y ∈ w.T.D,
     (a.S ∩ w.near z y).card ≤ 2*a.count z y ∧
     w.span z a.S ≤ 100*cap*a.count z y

structure Valid (a : Page (ZMod p)) : Prop where
  sub : a.S ⊆ w.T.D
  neg : a.neg ⊆ a.S
  good : w.limited a → w.tracks a

theorem init_valid : w.Valid blank := by
  refine ⟨empty_subset _,empty_subset _,?_⟩
  intro _ z _ y _
  simp [blank,span]

theorem controlled {a : Page (ZMod p)} (v : w.Valid a) (l : w.limited a) (z : ZMod p) :
    w.span z a.S ≤ edgeCap := by
  by_cases g : z ∈ w.T.D
  · exact (v.good l z g z g).2.trans (Nat.mul_le_mul_left _ (l z g z g))
  rw [w.span_out g]
  exact Nat.zero_le _

theorem stamp_valid {a : Page (ZMod p)} (v : w.Valid a) (b : Bool) {x}
    (hx : x ∈ w.T.D) : w.Valid (stamp a b x) := by
  refine ⟨insert_subset hx v.sub,?_,?_⟩
  · change signedInsert b x a.neg ⊆ insert x a.S
    unfold signedInsert
    split
    · exact insert_subset_insert x v.neg
    exact v.neg.trans (subset_insert _ _)
  intro l z hz y hy
  have prev : w.limited a := fun t ht u hu => (Nat.le_add_right _ 1).trans (l t ht u hu)
  have q := v.good prev
  obtain ⟨n,g⟩ := q z hz y hy
  have old := (q z hz x hx).1.trans (Nat.mul_le_mul_left 2 (prev z hz x hx))
  change ((insert x a.S) ∩ w.near z y).card ≤ 2*(a.count z y+1) ∧
    w.span z (insert x a.S) ≤ 100*cap*(a.count z y+1)
  constructor
  · have inc : insert x a.S ∩ w.near z y ⊆ insert x (a.S ∩ w.near z y) := by
      intro i h
      obtain ⟨u,d⟩ := mem_inter.mp h
      exact mem_insert.mpr ((mem_insert.mp u).imp_right (fun k => mem_inter.mpr ⟨k,d⟩))
    exact ((card_le_card inc).trans (card_insert_le _ _)).trans (by omega)
  refine (w.span_step z x a.S).trans ?_
  rw [Nat.mul_succ (100*cap) (a.count z y)]
  omega

theorem span_two {a : Page (ZMod p)} (v : w.Valid a) (l : w.limited a)
    {z x j} (hz : z ∈ w.T.D) (r : (x,j) ∈ w.rows) :
    w.span z (a.S ∪ w.ends (x,j)) ≤ w.span z a.S + 100*cap := by
  obtain ⟨_,hj,_,hu⟩ := w.labels r
  have z₁ := ((v.good l z hz j hj).1).trans (Nat.mul_le_mul_left _ (l z hz j hj))
  have z₂ := ((v.good l z hz _ hu).1).trans (Nat.mul_le_mul_left _ (l z hz _ hu))
  let u := w.leaf x j
  have inc : insert u a.S ∩ w.near z j ⊆ insert u (a.S ∩ w.near z j) := by
    intro i h
    obtain ⟨a,b⟩ := mem_inter.mp h
    exact mem_insert.mpr ((mem_insert.mp a).imp_right (fun k => mem_inter.mpr ⟨k,b⟩))
  have h' := ((card_le_card inc).trans (card_insert_le _ _))
  have eq : a.S ∪ w.ends (x,j) = insert j (insert u a.S) := by
    ext i; simp only [ends,tail,u,mem_insert,mem_union,mem_singleton]; tauto
  rw [eq]
  refine (w.span_step z j (insert u a.S)).trans ?_
  have b := w.span_step z u a.S
  change (a.S ∩ w.near z u).card ≤ 2*cap at z₂
  have positive : 0 < cap := by unfold cap; norm_num
  omega

end Tab.Residual
end
#print axioms Tab.Residual.stamp_valid
#print axioms Tab.Residual.span_two

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
theorem ink_valid {a : Page (ZMod p)} (v : w.Valid a) (b : Bool) {x j}
    (r : (x,j) ∈ w.rows) : w.Valid (w.ink a b x j) := by
  refine ⟨union_subset v.sub (w.ends_mem r),?_,?_⟩
  · have j' : j ∈ a.S ∪ w.ends (x,j) := mem_union_right _ (mem_insert_self _ _)
    have u' : w.leaf x j ∈ a.S ∪ w.ends (x,j) :=
      mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
    have n : a.neg ⊆ a.S ∪ w.ends (x,j) := v.neg.trans subset_union_left
    change signedInsert _ _ _ ⊆ _
    cases b
    · exact insert_subset j' n
    exact insert_subset u' n
  intro l z hz y hy
  have prev : w.limited a := fun t ht u hu =>
    (Nat.le_add_right (a.count t u) _).trans (l t ht u hu)
  obtain ⟨n,g⟩ := v.good prev z hz y hy
  change ((a.S ∪ w.ends (x,j)) ∩ w.near z y).card ≤
      2*(a.count z y + if w.charge a.S z y x j then 1 else 0) ∧
      w.span z (a.S ∪ w.ends (x,j)) ≤ 100*cap*(a.count z y +
        if w.charge a.S z y x j then 1 else 0)
  by_cases h : w.charge a.S z y x j
  · rw [if_pos h,Nat.mul_succ (100*cap)]
    constructor
    · have sub : (a.S ∪ w.ends (x,j)) ∩ w.near z y ⊆ (a.S ∩ w.near z y) ∪ w.ends (x,j) := by
        intro i hi
        obtain ⟨e,d⟩ := mem_inter.mp hi
        exact mem_union.mpr ((mem_union.mp e).imp_left (fun k => mem_inter.mpr ⟨k,d⟩))
      have k : (w.ends (x,j)).card ≤ 2 := card_le_two
      exact (card_le_card sub).trans ((card_union_le _ _).trans (by omega))
    exact (w.span_two v prev hz r).trans (Nat.add_le_add_right g _)
  rw [if_neg h,add_zero]
  refine ⟨le_trans (card_le_card ?_) n,(w.unchanged h).trans g⟩
  intro i hi
  obtain ⟨e,d⟩ := mem_inter.mp hi
  rcases mem_union.mp e with e|e
  · exact mem_inter.mpr ⟨e,d⟩
  exact (h (Or.inl (not_disjoint_iff.mpr ⟨i,e,d⟩))).elim

end Tab.Residual
end
#print axioms Tab.Residual.ink_valid
#print axioms Tab.Residual.controlled

end Green27.Sparse

end

/- 51. Green27.WalkSign -/
section

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def sumSigns (S N : Finset (ZMod p)) := ∑ y ∈ S, if y ∈ N then -y else y
def Page.val (a : Page (ZMod p)) := sumSigns a.S a.neg
def Page.wt (a : Page (ZMod p)) (f : ZMod p → ℝ) := ∏ y ∈ a.S, f y

theorem insert_val {S N : Finset (ZMod p)} (b : Bool) {x : ZMod p}
    (fresh : x ∉ S) (hn : x ∉ N) :
    sumSigns (insert x S) (signedInsert b x N) = sig b x + sumSigns S N := by
  unfold sumSigns
  rw [sum_insert fresh]
  congr 1
  · cases b <;> simp [signedInsert,sig,hn]
  apply sum_congr rfl
  intro y hy
  have ne : y ≠ x := fun e => fresh (e ▸ hy)
  cases b <;> simp [signedInsert,ne]

theorem stamp_val {a : Page (ZMod p)} (v : w.Valid a) (b : Bool) {x : ZMod p}
    (f : x ∉ a.S) : (stamp a b x).val = sig b x + a.val :=
  insert_val b f (fun k => f (v.neg k))

theorem clear {a : Page (ZMod p)} {x j : ZMod p}
    (r : (x,j) ∈ w.rows) (no : ¬w.clash a.S x j) :
    j ∉ insert (w.leaf x j) a.S ∧ w.leaf x j ∉ a.S ∧ w.next x j ∉ (a.S ∪ w.ends (x,j)) := by
  have dis : Disjoint (w.ends (x,j)) a.S := by
    by_contra h
    exact no (Or.inl h)
  obtain ⟨n,u,v⟩ := w.distinct r
  have h := disjoint_left.mp dis
  refine ⟨fun k => (mem_insert.mp k).elim u (h (mem_insert_self _ _)),
    h (mem_insert_of_mem (mem_singleton_self _)),?_⟩
  intro k
  rcases mem_union.mp k with k|k
  · exact no (Or.inr k)
  exact (mem_insert.mp k).elim n.symm (fun e => v (mem_singleton.mp e))

theorem ink_val {a : Page (ZMod p)} (v : w.Valid a) (b : Bool) {x j : ZMod p}
    (r : (x,j) ∈ w.rows) (no : ¬w.clash a.S x j) :
    (w.ink a b x j).val = sig (!b) j + (sig b (w.leaf x j) + a.val) := by
  obtain ⟨e,f,_⟩ := w.clear r no
  have jl : j ∉ signedInsert b (w.leaf x j) a.neg := by
    intro k
    apply e
    unfold signedInsert at k
    split at k
    · exact insert_subset_insert _ v.neg k
    exact mem_insert_of_mem (v.neg k)
  simp only [Page.val,ink,ends,tail,union_insert,union_singleton]
  rw [insert_val _ e jl,insert_val _ f (fun k => f (v.neg k))]

theorem ink_weight {a : Page (ZMod p)} (b : Bool) {x j : ZMod p}
    (r : (x,j) ∈ w.rows) (no : ¬w.clash a.S x j) (f : ZMod p → ℝ) :
    (w.ink a b x j).wt f = f j*f (w.leaf x j)*a.wt f := by
  obtain ⟨e,k,_⟩ := w.clear r no
  simp only [Page.wt,ink,ends,tail,union_insert,union_singleton]
  rw [prod_insert e,prod_insert k,mul_assoc]

theorem signedErr (b : Bool) {x j : ZMod p} (r : (x,j) ∈ w.rows) :
    Word w.M w.height (sig b (w.err x j)) := by
  cases b
  · exact w.error r
  exact (w.error r).neg

theorem signedSub (b : Bool) (x j : ZMod p) :
    sig b x = sig b (w.next x j) + sig b (w.leaf x j) + sig (!b) j + sig b (w.err x j) := by
  cases b <;> simp only [sig,Bool.not_true,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,err] <;> abel

structure Post (a c : Page (ZMod p)) (b : Bool) (x : ZMod p) (k : ℕ) : Prop where
  valid : w.Valid c
  size : c.S.card ≤ a.S.card + k
  exactness : Word w.M (k*w.height) (a.val + sig b x - c.val)

theorem terminal {a : Page (ZMod p)} (v : w.Valid a) (b : Bool) {x : ZMod p}
    (hx : x ∈ w.T.D) (no : x ∉ a.S) : w.Post a (stamp a b x) b x 1 := by
  refine ⟨w.stamp_valid v b hx,card_insert_le _ _,?_⟩
  rw [w.stamp_val v b no,add_comm,sub_self]
  exact Word.empty

end Tab.Residual
end
#print axioms Tab.Residual.ink_val
#print axioms Tab.Residual.ink_weight
#print axioms Tab.Residual.terminal

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
theorem ink_card (a : Page (ZMod p)) (b : Bool) (x j : ZMod p) :
    (w.ink a b x j).S.card ≤ a.S.card + 2 :=
  (card_union_le _ _).trans (Nat.add_le_add_left card_le_two _)

theorem path_step {a c : Page (ZMod p)} (v : w.Valid a) {b : Bool} {x j : ZMod p}
    (r : (x,j) ∈ w.rows) (no : ¬w.clash a.S x j) {k}
    (h : w.Post (w.ink a b x j) c b (w.next x j) k) : w.Post a c b x (k+2) := by
  refine ⟨h.valid,by have := h.size; have := w.ink_card a b x j; omega,?_⟩
  have e := h.exactness.add (w.signedErr b r)
  rw [w.ink_val v b r no] at e
  rw [w.signedSub b x j]
  convert e.raise (show k*w.height+w.height ≤ (k+2)*w.height by rw [add_mul]; omega) using 1
  abel

theorem tree_step {a c d e : Page (ZMod p)} {b : Bool} {x j : ZMod p}
    (r : (x,j) ∈ w.rows) {k : ℕ} (pos : 1 ≤ k)
    (u : w.Post a c b (w.next x j) k) (v : w.Post c d b (w.leaf x j) k)
    (t : w.Post d e (!b) j k) : w.Post a e b x (4*k) := by
  refine ⟨t.valid,by have := t.size; have := v.size; have := u.size; omega,?_⟩
  have z := ((u.exactness.add v.exactness).add t.exactness).add (w.signedErr b r)
  have le : k*w.height+k*w.height+k*w.height+w.height ≤ 4*k*w.height := by
    rw [mul_assoc]
    have a := Nat.le_mul_of_pos_left w.height pos
    omega
  rw [w.signedSub b x j]
  convert z.raise le using 1
  abel

def slots (h d : ℕ) := 4^d*(2*h+1)
theorem slots_succ (h d : ℕ) : slots h (d+1) = 4*slots h d := by
  unfold slots; rw [pow_succ',mul_assoc]
theorem slots_pos (h d : ℕ) : 1 ≤ slots h d := by
  change 0 < slots h d
  unfold slots; positivity

end Tab.Residual
end
#print axioms Tab.Residual.path_step
#print axioms Tab.Residual.tree_step

end Green27.Sparse

end

/- 52. Green27.WalkLaw -/
section

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab

/-- A positive linear expectation of mass at most one. Killed choices
contribute zero, including when the test function is constant one. -/
structure Law (X : Type) where
  E : (X → ℝ) → ℝ
  add : ∀ f g, E (fun x => f x+g x) = E f+E g
  scale : ∀ c f, E (fun x => c*f x) = c*E f
  mono : ∀ {f g}, (∀ x, f x ≤ g x) → E f ≤ E g
  one : E (fun _ => 1) ≤ 1

namespace Law
variable {X Y : Type} (u : Law X)
def mass := u.E fun _ => 1
theorem zero : u.E (fun _ => 0) = 0 := by simpa using u.scale 0 (fun _ => 1)
theorem pos {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ u.E f :=
  u.zero.ge.trans (u.mono h)
theorem mass_pos : 0 ≤ u.mass := u.pos fun _ => zero_le_one
theorem const (c : ℝ) : u.E (fun _ => c) = c*u.mass := by
  simpa [mass] using u.scale c (fun _ => 1)
theorem sub (f g : X → ℝ) : u.E (fun x => f x-g x) = u.E f - u.E g := by
  simpa [sub_eq_add_neg,u.add] using congrArg (fun z => u.E f + z) (u.scale (-1) g)
theorem sum {I : Type*} (s : Finset I) (f : I → X → ℝ) :
    u.E (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, u.E (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [u.zero]
  | @insert i s hi ih => simp only [sum_insert hi,u.add,ih]

def dead : Law X where
  E := fun _ => 0
  add := by simp
  scale := by simp
  mono := fun _ => le_rfl
  one := zero_le_one
def single (x : X) : Law X where
  E := fun f => f x
  add := fun _ _ => rfl
  scale := fun _ _ => rfl
  mono := fun h => h _
  one := le_rfl
def bind (v : X → Law Y) : Law Y where
  E := fun f => u.E fun x => (v x).E f
  add := by
    intro f g
    simp only [Law.add]
  scale := by
    intro c f
    simp only [Law.scale]
  mono := fun h => u.mono (fun x => (v x).mono h)
  one := (u.mono (fun x => (v x).one)).trans u.one

structure Ensures (P : X → Prop) : Prop where
  le : ∀ {f g : X → ℝ}, (∀ x, P x → f x ≤ g x) → u.E f ≤ u.E g
variable {u}
theorem Ensures.strengthen {P Q : X → Prop} (t : u.Ensures P)
    (h : ∀ x, P x → Q x) : u.Ensures Q :=
  ⟨fun k => t.le (fun x a => k x (h x a))⟩
theorem Ensures.bind {P : X → Prop} {Q : Y → Prop} {v : X → Law Y}
    (t : u.Ensures P) (h : ∀ x, P x → (v x).Ensures Q) : (u.bind v).Ensures Q :=
  ⟨fun k => t.le (fun x a => (h x a).le k)⟩
theorem Ensures.eq {P : X → Prop} (t : u.Ensures P) {f g : X → ℝ}
    (h : ∀ x, P x → f x = g x) : u.E f = u.E g :=
  le_antisymm (t.le (fun x a => (h x a).le)) (t.le (fun x a => (h x a).ge))
theorem dead_aux {P : X → Prop} : dead.Ensures P := ⟨fun _ => le_rfl⟩
theorem single_aux {P : X → Prop} {x} (h : P x) : (single x).Ensures P := ⟨fun k => k x h⟩
theorem Ensures.lower {P : X → Prop} (t : u.Ensures P) {f : X → ℝ} {c : ℝ}
    (h : ∀ x, P x → c ≤ f x) : c*u.mass ≤ u.E f := (u.const c).ge.trans (t.le h)
theorem Ensures.upper {P : X → Prop} (t : u.Ensures P) {f : X → ℝ} {c : ℝ}
    (h : ∀ x, P x → f x ≤ c) : u.E f ≤ c*u.mass := (t.le h).trans (u.const c).le
end Law
end Tab
end
#print axioms Tab.Law.Ensures.bind

end Green27.Sparse

end

/- 53. Green27.WalkTree -/
section

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def pick (x : ZMod p) : Law (ZMod p) where
  E := w.draw x
  add := w.draw_add x
  scale := w.draw_mul x
  mono := fun k => w.draw_mono (fun _ _ => k _)
  one := w.draw_one x

theorem pick_ok (x) : (w.pick x).Ensures fun j => (x,j) ∈ w.rows :=
  ⟨fun h => w.draw_mono h⟩

def path : ℕ → Page (ZMod p) → Bool → ZMod p → Law (Page (ZMod p))
  | 0, a, b, x => Law.single (stamp a b x)
  | k+1, a, b, x => (w.pick x).bind fun j =>
      if w.clash a.S x j then Law.dead else
      path k (w.ink a b x j) b (w.next x j)

theorem path_eval (k : ℕ) (a : Page (ZMod p)) (b : Bool) (x : ZMod p)
    (f : Page (ZMod p) → ℝ) :
    (w.path (k+1) a b x).E f =
      w.draw x (fun j => if w.clash a.S x j then 0 else
        (w.path k (w.ink a b x j) b (w.next x j)).E f) := by
  rw [path]
  change w.draw x _ = _
  congr 1
  funext j
  dsimp only
  split <;> rfl

theorem path_exact (k : ℕ) {a : Page (ZMod p)} (v : w.Valid a)
    (b : Bool) {x : ZMod p} (hx : x ∈ w.T.D) (free : k=0 → x ∉ a.S) :
    (w.path k a b x).Ensures fun c => w.Post a c b x (2*k+1) := by
  induction k generalizing a x with
  | zero =>
    rw [path]
    apply Law.single_aux
    exact (w.terminal v b hx (free rfl))
  | succ k ih =>
    rw [path]
    apply (w.pick_ok x).bind
    intro j r
    split
    · exact Law.dead_aux
    rename_i no
    have u := ih (w.ink_valid v b r) (w.labels r).2.2.1 (fun _ => (w.clear r no).2.2)
    rw [show 2*(k+1)+1=2*k+1+2 by omega]
    exact u.strengthen (fun _ e => w.path_step v r no e)

def tree (h : ℕ) : ℕ → Page (ZMod p) → Bool → ZMod p → Law (Page (ZMod p))
  | 0, a, b, x => w.path h a b x
  | d+1, a, b, x => (w.pick x).bind fun j =>
      (tree h d a b (w.next x j)).bind fun c =>
        (tree h d c b (w.leaf x j)).bind fun e =>
          tree h d e (!b) j

theorem tree_exact {h : ℕ} (pos : 0 < h) (d : ℕ) {a : Page (ZMod p)}
    (v : w.Valid a) (b : Bool) {x} (hx : x ∈ w.T.D) :
    (w.tree h d a b x).Ensures fun t => w.Post a t b x (slots h d) := by
  induction d generalizing a b x with
  | zero =>
    rw [tree,slots,pow_zero,one_mul]
    exact w.path_exact h v b hx (by omega)
  | succ d ih =>
    rw [tree,slots_succ]
    apply (w.pick_ok x).bind
    intro j r
    obtain ⟨_,hj,hn,hl⟩ := w.labels r
    apply (ih v b hn).bind
    intro c u
    apply (ih u.valid b hl).bind
    intro e t
    exact (ih t.valid (!b) hj).strengthen (fun _ f => w.tree_step r (slots_pos h d) u t f)

def sample (h : ℕ) (x : ZMod p) :=
  (w.tree h 3 blank false x).bind fun a =>
    if w.limited a then Law.single a else Law.dead

def Good (h : ℕ) (x : ZMod p) (a : Page (ZMod p)) :=
  a.S ⊆ w.T.D ∧ a.neg ⊆ a.S ∧ a.S.card ≤ slots h 3 ∧
    (∀ z, w.span z a.S ≤ edgeCap) ∧
    Word w.M (slots h 3*w.height) (x-a.val)

theorem sample_exact {h : ℕ} (pos : 0<h) {x : ZMod p} (hx : x ∈ w.T.D) :
    (w.sample h x).Ensures (w.Good h x) := by
  apply (w.tree_exact pos 3 w.init_valid false hx).bind
  intro a e
  split
  · rename_i l
    apply Law.single_aux
    refine ⟨e.valid.sub,e.valid.neg,by simpa [blank] using e.size,w.controlled e.valid l,?_⟩
    have b : (blank (p:=p)).val = 0 := by simp [blank,Page.val,sumSigns]
    simpa [b,sig] using e.exactness
  exact Law.dead_aux

end Tab.Residual
end
#print axioms Tab.Residual.tree_exact
#print axioms Tab.Residual.sample_exact

end Green27.Sparse

end

/- 54. Green27.WalkLength -/
section

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def period (n : ℕ) := ⌈(beta/3000)*Real.log n⌉₊
def len (n : ℕ) := 3*period n
def tExp : ℝ := 0.00000000005
def stake (n : ℕ) := (n:ℝ)^tExp
def drift (n : ℕ) := (n:ℝ)^(-0.0000000001:ℝ)

variable {n : ℕ}
theorem period_bound (s : Scale n) :
    0 < period n ∧ (beta/3000)*Real.log n ≤ period n ∧
    (period n:ℝ) ≤ (beta/3000)*Real.log n + 1 := by
  have a : 0 < (beta/3000)*Real.log n :=
    mul_pos (by norm_num [beta]) (Real.log_pos s.lt)
  exact ⟨Nat.ceil_pos.mpr a,Nat.le_ceil _,(Nat.ceil_lt_add_one a.le).le⟩

theorem len_pos (s : Scale n) : 0 < len n := Nat.mul_pos (by norm_num) (period_bound s).1

theorem len_cost (s : Scale n) : Cost n (len n) (5*gap) := by
  have a := s.log_cost
  have u := s.const (by norm_num [beta] : (0:ℝ) ≤ beta/3000) (by norm_num [beta])
  have t := (u.prod a s).sum (s.const (by norm_num : (0:ℝ)≤1) (by norm_num)) s
      (d:=4*gap) (by norm_num [gap]) (by norm_num [gap])
  have c := t.smaller (Nat.cast_nonneg _) (period_bound s).2.2
  unfold len
  push_cast
  exact ((s.const (by norm_num) (by norm_num)).prod c s).up s (by norm_num [gap])

theorem slot_cost (s : Scale n) : Cost n (slots (len n) 3) (9*gap) := by
  have h := (s.const (by norm_num : (0:ℝ)≤2) (by norm_num)).prod (len_cost s) s
  have b := h.sum (s.const (by norm_num : (0:ℝ)≤1) (by norm_num)) s (d:=7*gap)
    (by norm_num [gap]) (by norm_num [gap])
  unfold slots
  push_cast
  exact ((s.const (by norm_num) (by norm_num)).prod b s).up s (by norm_num [gap])

theorem room {a : Page (ZMod p)} (s : Scale A.card)
    (b : a.S.card ≤ slots (len A.card) 3) : Cost A.card a.S.card thinExp :=
  ((slot_cost s).smaller (Nat.cast_nonneg _) (Nat.cast_le.mpr b)).up s (by norm_num [gap,thinExp])

theorem ten_growth (s : Scale n) : Cost n ((10:ℝ)^(len n + 3)) (beta/20) := by
  refine ⟨by positivity,?_⟩
  apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos s.pos _)).mp
  rw [Real.log_pow,Real.log_rpow s.pos]
  have l : Real.log 10 ≤ 9 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)).trans (by norm_num)
  have d := Real.log_le_log (by norm_num : (0:ℝ)<10^20) s.huge
  rw [Real.log_pow,Real.log_rpow s.pos] at d
  have ln : 1/2 ≤ Real.log 10 := by
    have b := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(10:ℝ)⁻¹)
    rw [Real.log_inv] at b
    linarith
  have e := (period_bound s).2.2
  refine (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg _)).trans ?_
  unfold len
  norm_num [beta,gap] at d e ⊢
  linarith

theorem stake_large (s : Scale n) : (8:ℝ) ≤ stake n :=
  ((s.const (by norm_num) (by norm_num)).up s (b:=tExp) (by norm_num [tExp,gap])).2

theorem drift_pay (s : Scale n) :
    stake n*(2*tiny n) + (stake n)^4*tiny n ≤ drift n := by
  have t := s.npow tExp
  have a := t.prod ((s.const (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).prod (s.npow stepExp) s) s
  have b := (t.times 4 s).prod (s.npow stepExp) s
  exact (a.sum b s (d:=-0.0000000001) (by norm_num [gap,tExp,stepExp])
    (by norm_num [gap,tExp,stepExp])).2

theorem drift_pow (s : Scale n) :
    (1+drift n)^(len n) ≤ 2 := by
  have d : 0 ≤ drift n := Real.rpow_nonneg s.pos.le _
  have p : (0:ℝ) < 1+drift n := by linarith
  apply (Real.log_le_log_iff (by positivity) (by norm_num)).mp
  rw [Real.log_pow]
  have e := Real.log_le_sub_one_of_pos p
  have b := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
  rw [Real.log_inv] at b
  have z : (len n:ℝ)*drift n*2 ≤ 1 := by
    have k := ((len_cost s).prod (s.npow (-0.0000000001)) s).prod
      (s.const (by norm_num : (0:ℝ) ≤ 2) (by norm_num)) s
    simpa [drift] using (k.up s (b:=0) (by norm_num [gap])).2
  linarith only [z,b,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (len n) (α:=ℝ))]

end Tab.Residual
end
#print axioms Tab.Residual.ten_growth
#print axioms Tab.Residual.drift_pow

end Green27.Sparse

end

/- 55. Green27.WalkRisk -/
section

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def base (x : ZMod p) := w.lossAt x + if x ∈ w.T.D then tiny A.card else 0
def risk : ℕ → ZMod p → ℝ
  | 0 => fun _ => 0
  | k+1 => fun x => w.base x + w.major (risk k) x

theorem tiny_pos (n : ℕ) : 0 ≤ tiny n := Real.rpow_nonneg (Nat.cast_nonneg _) _
theorem risk_pos (k : ℕ) (x) : 0 ≤ w.risk k x := by
  induction k generalizing x with
  | zero => exact le_rfl
  | succ k ih =>
    rw [risk]
    refine add_nonneg (add_nonneg (w.loss_pos _) ?_) (w.major_pos ih x)
    split
    · exact tiny_pos _
    exact le_rfl

theorem risk_on (k : ℕ) {x} (hx : x ∈ w.T.D) :
    w.risk (k+1) x = (1-w.draw x (fun _ => 1)) + tiny A.card + w.major (w.risk k) x := by
  simp only [risk,base,lossAt,if_pos hx]

theorem base_mass (s : Scale A.card) :
    ∑ x, w.base x ≤ (A.card:ℝ)^(1-0.90*beta) := by
  unfold base
  rw [sum_add_distrib,w.loss_sum,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
  have m : Cost A.card w.massN 1 := ⟨Nat.cast_nonneg _,by
    rw [Real.rpow_one]; exact Nat.cast_le.mpr (w.bounds s).2⟩
  exact ((w.missing_sum s).sum (m.prod (s.npow stepExp) s) s (d:=1-0.90*beta)
    (by norm_num [gap,beta]) (by norm_num [gap,beta,stepExp])).2

theorem risk_mass (s : Scale A.card) (k : ℕ) :
    ∑ x, w.risk k x ≤ 10^k * (A.card:ℝ)^(1-0.90*beta) := by
  have nn := Real.rpow_nonneg s.pos.le (1-0.90*beta)
  induction k with
  | zero => simpa [risk] using nn
  | succ k ih =>
    simp only [risk,sum_add_distrib]
    rw [pow_succ]
    have a := w.major_total (w.risk_pos k)
    have b := le_mul_of_one_le_left nn (one_le_pow₀ (n:=k) (by norm_num : (1:ℝ) ≤ 10))
    linarith only [a,b,ih,w.base_mass s]

def roots := w.T.D.filter (fun x => w.risk (len A.card+3) x ≤ 1/4)

theorem few (s : Scale A.card) : Cost A.card (w.T.D \ w.roots).card badExp := by
  let k := len A.card+3
  have a : ((w.T.D \ w.roots).card:ℝ) ≤ 4*∑ x, w.risk k x := by
    have u : ∑ _ ∈ w.T.D \ w.roots, (1:ℝ) ≤ ∑ x ∈ w.T.D \ w.roots, 4*w.risk k x := by
      apply sum_le_sum
      intro x hx
      have z : ¬w.risk k x ≤ 1/4 := fun b =>
        (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,b⟩)
      linarith
    rw [sum_const,nsmul_eq_mul,mul_one] at u
    rw [mul_sum]
    exact u.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ =>
      mul_nonneg (by norm_num) (w.risk_pos k y)))
  have b := (ten_growth s).prod (s.npow (1-0.90*beta)) s
  have c := b.smaller (sum_nonneg (fun x _ => w.risk_pos k x)) (w.risk_mass s k)
  have d := (s.const (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).prod c s
  exact (d.smaller (Nat.cast_nonneg _) a).up s (by norm_num [badExp,gap,beta])

end Tab.Residual
end
#print axioms Tab.Residual.few

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
theorem path_mass (s : Scale A.card) (k : ℕ) {a : Page (ZMod p)}
    (small : a.S.card + (2*k+1) ≤ slots (len A.card) 3)
    (b : Bool) {x : ZMod p} (hx : x ∈ w.T.D) :
    1-w.risk k x ≤ (w.path k a b x).mass := by
  induction k generalizing a x with
  | zero => rw [risk,path,sub_zero]; exact le_rfl
  | succ k ih =>
    rw [Law.mass,path_eval,w.risk_on k hx]
    have bad := w.collision s x (room s (a:=a) (by omega))
    have prev := w.move_major (w.risk_pos k) x
    have cmp : w.draw x (fun _ => 1) -
          w.draw x (fun j => if w.clash a.S x j then 1 else 0) - w.move (w.risk k) x ≤
        w.draw x (fun j => if w.clash a.S x j then 0 else
          (w.path k (w.ink a b x j) b (w.next x j)).E (fun _ => 1)) := by
      unfold move
      rw [← draw_sub,← draw_sub]
      apply w.draw_mono
      intro j r
      split
      · linarith [w.risk_pos k (w.next x j)]
      rw [sub_zero]
      exact ih (a:=w.ink a b x j) (by have := w.ink_card a b x j; omega) (w.labels r).2.2.1
    linarith only [cmp,bad,prev]

end Tab.Residual
end
#print axioms Tab.Residual.path_mass

theorem Tab.Law.combine_lower {X Y : Type} {u : Tab.Law X} {v : X → Tab.Law Y}
    {P : X → Prop} (good : u.Ensures P) {a b : ℝ}
    (l : 1-a ≤ u.mass) (pos : 0 ≤ b)
    (low : ∀ x, P x → 1-b ≤ (v x).mass) :
    1-(a+b) ≤ (u.bind v).mass := by
  change 1-(a+b) ≤ u.E (fun x => (v x).mass)
  refine le_trans ?_ (good.lower low)
  have cap : u.mass ≤ 1 := u.one
  linarith only [l,mul_le_mul_of_nonneg_left cap pos]

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
theorem tree_mass (s : Scale A.card) (d : ℕ) {a : Page (ZMod p)} (v : w.Valid a)
    (small : a.S.card + slots (len A.card) d ≤ slots (len A.card) 3)
    (b : Bool) {x} (hx : x ∈ w.T.D) :
    1-w.risk (len A.card+d) x ≤ (w.tree (len A.card) d a b x).mass := by
  let h := len A.card
  induction d generalizing a b x with
  | zero =>
    rw [tree,Nat.add_zero]
    exact w.path_mass s _ (by simpa [slots] using small) b hx
  | succ d ih =>
    let k := h+d
    have prev := w.full_major (w.risk_pos k) x
    rw [← Nat.add_assoc,w.risk_on k hx,tree]
    rw [slots_succ] at small
    refine le_trans (b:=w.draw x (fun _ => 1) - w.full (w.risk k) x) ?_ ?_
    · linarith only [prev,tiny_pos A.card]
    unfold full
    rw [← draw_sub]
    apply w.draw_mono
    intro j r
    obtain ⟨_,hj,hn,hl⟩ := w.labels r
    rw [add_assoc]
    apply Law.combine_lower (w.tree_exact (len_pos s) d v b hn)
      (ih v (by omega) b hn) (add_nonneg (w.risk_pos _ _) (w.risk_pos _ _))
    intro c u
    apply Law.combine_lower (w.tree_exact (len_pos s) d u.valid b hl)
      (ih u.valid (by have := u.size; omega) b hl) (w.risk_pos _ _)
    intro e t
    exact ih t.valid (by have := t.size; have := u.size; omega) (!b) hj

theorem raw_mass (s : Scale A.card) {x} (hx : x ∈ w.roots) :
    3/4 ≤ (w.tree (len A.card) 3 blank false x).mass := by
  obtain ⟨hi,b⟩ := mem_filter.mp hx
  refine le_trans ?_ (w.tree_mass s 3 w.init_valid (by simp [blank]) false hi)
  linarith

end Tab.Residual
end
#print axioms Tab.Residual.raw_mass

end Green27.Sparse

end

/- 56. Green27.WalkPotential -/
section

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def adj (z x : ZMod p) :=
    stake A.card * w.both z x +
    (stake A.card)^2 * w.move (w.both z) x +
    (stake A.card)^3 * w.move (w.move (w.both z)) x

theorem stake_pos (s : Scale A.card) : 0 < stake A.card :=
  Real.rpow_pos_of_pos s.pos _
theorem stake_one (s : Scale A.card) : 1 ≤ stake A.card :=
  le_trans (by norm_num) (stake_large s)
theorem drift_pos (s : Scale A.card) : 0 ≤ drift A.card :=
  Real.rpow_nonneg s.pos.le _
theorem adj_pos (s : Scale A.card) (z x : ZMod p) : 0 ≤ w.adj z x := by
  have p := stake_pos s
  unfold adj
  exact add_nonneg (add_nonneg (mul_nonneg p.le (w.both_pos _ _))
    (mul_nonneg (by positivity) (w.move_pos (w.both_pos z) x)))
    (mul_nonneg (by positivity) (w.move_pos (w.move_pos (w.both_pos z)) x))

theorem adj_cap (s : Scale A.card) (z x : ZMod p) : 1+w.adj z x ≤ (stake A.card)^4 := by
  let t := stake A.card
  have p := stake_one s
  have two (i) : w.move (w.both z) i ≤ 2 := w.draw_le (by norm_num) (fun _ _ => w.both_cap _ _)
  have two' : w.move (w.move (w.both z)) x ≤ 2 :=
    w.draw_le (by norm_num) (fun _ _ => two _)
  have l (a : ℕ) (ha : a ≤ 3) {u : ℝ} (h : u ≤ 2) :
      t^a*u ≤ t^3*2 :=
    (mul_le_mul_of_nonneg_left h (pow_nonneg (stake_pos s).le a)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ p ha) (by norm_num))
  have a := l 1 (by norm_num) (w.both_cap z x)
  rw [pow_one] at a
  have b := l 2 (by norm_num) (two x)
  have c := l 3 (by norm_num) two'
  have d : 1 ≤ t^3 := one_le_pow₀ p
  have e := mul_le_mul_of_nonneg_left (stake_large s) (show 0 ≤ t^3 by linarith)
  change 1+(t*_ + t^2*_ + t^3*_) ≤ t^4
  change t^3*8 ≤ t^3*t at e
  linarith only [a,b,c,d,e]

theorem cancel_echo (s : Scale A.card) (x z : ZMod p) :
    stake A.card*(2*tiny A.card + w.both z x) + stake A.card*w.move (w.adj z) x ≤
    w.adj z x + drift A.card := by
  have c := mul_le_mul_of_nonneg_left (w.both_rare s z x)
    (pow_nonneg (stake_pos s).le 4)
  have m : w.move (w.adj z) x = stake A.card*w.move (w.both z) x +
      stake A.card^2*w.move (w.move (w.both z)) x +
      stake A.card^3*w.move (w.move (w.move (w.both z))) x := by
    change w.draw x (fun j => w.adj z (w.next x j)) = _
    simp only [adj,draw_add,draw_mul]
    rfl
  rw [m]
  unfold adj
  linarith only [c,drift_pay s]

theorem exp_step (s : Scale A.card) {a : Page (ZMod p)}
    (small : Cost A.card a.S.card thinExp) (z y x : ZMod p) :
    w.draw x (fun j => (if w.charge a.S z y x j then stake A.card else 1) *
         (1+w.adj z (w.next x j))) ≤ (1+drift A.card)*(1+w.adj z x) := by
  let t := stake A.card
  have p := stake_pos s
  have u := w.charge_cost s z y x small
  have h : w.draw x (fun j => (if w.charge a.S z y x j then t else 1) *
         (1+w.adj z (w.next x j))) ≤
      w.draw x (fun _ => 1) + t*w.draw x (fun j => if w.charge a.S z y x j then 1 else 0)
      + t*w.move (w.adj z) x := by
    unfold move
    rw [← draw_mul,← draw_mul,← draw_add,← draw_add]
    apply w.draw_mono
    intro j _
    split
    · linarith
    have k := mul_le_mul_of_nonneg_right (show 1 ≤ t from stake_one s)
      (w.adj_pos s z (w.next x j))
    linarith
  exact h.trans (by
    unfold t
    linarith only [mul_le_mul_of_nonneg_left u p.le,w.cancel_echo s x z,w.draw_one x,
      mul_nonneg (drift_pos s) (w.adj_pos s z x)])

end Tab.Residual
end
#print axioms Tab.Residual.cancel_echo
#print axioms Tab.Residual.exp_step

end Green27.Sparse

end

/- 57. Green27.WalkMoment -/
section

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def pot (t : ℝ) (z y : ZMod p) (a : Page (ZMod p)) := t^(a.count z y)

theorem path_aux (s : Scale A.card) (k : ℕ) (z y : ZMod p) {a : Page (ZMod p)}
    (small : a.S.card + (2*k+1) ≤ slots (len A.card) 3)
    (b : Bool) (x : ZMod p) :
    (w.path k a b x).E (pot (stake A.card) z y) ≤
      (1+drift A.card)^k * stake A.card * pot (stake A.card) z y a * (1+w.adj z x) := by
  let t := stake A.card
  have tp : 0 < t := stake_pos s
  have dp := drift_pos s
  induction k generalizing a x with
  | zero =>
    rw [path,pow_zero,one_mul]
    change t^(a.count z y + 1) ≤ t*t^(a.count z y) * (1+w.adj z x)
    rw [pow_succ']
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (w.adj_pos s _ _))
  | succ k ih =>
    let c := (1+drift A.card)^k*t*pot t z y a
    have cp : 0 ≤ c := by unfold c pot; positivity
    rw [path_eval]
    have e := mul_le_mul_of_nonneg_left (w.exp_step s (a:=a)
      (room s (a:=a) (by omega)) z y x) cp
    refine le_trans ?_ (e.trans (le_of_eq ?_))
    · rw [← draw_mul]
      apply w.draw_mono
      intro j _
      by_cases stop : w.clash a.S x j
      · rw [if_pos stop]
        have u := w.adj_pos s z (w.next x j)
        apply mul_nonneg cp
        exact mul_nonneg (by split; exact tp.le; norm_num) (by linarith)
      rw [if_neg stop]
      refine (ih (a:=w.ink a b x j) (by have := w.ink_card a b x j; omega)
        (w.next x j)).trans (le_of_eq ?_)
      unfold c t
      simp only [pot,ink,pow_add]
      split <;> ring
    · unfold c t
      rw [pow_succ (1+drift A.card)]
      ring

theorem path_moment (s : Scale A.card) (z y : ZMod p) {a : Page (ZMod p)}
    (small : a.S.card + (2*len A.card+1) ≤ slots (len A.card) 3)
    (b : Bool) (x : ZMod p) :
    (w.path (len A.card) a b x).E (pot (stake A.card) z y) ≤
      (stake A.card)^6 * pot (stake A.card) z y a := by
  have t := stake_pos s
  have d := drift_pos s
  have u := (drift_pow s).trans ((show (2:ℝ) ≤ 8 by norm_num).trans (stake_large s))
  refine (w.path_aux s _ z y small b x).trans ?_
  have v : 0 ≤ pot (stake A.card) z y a := pow_nonneg t.le _
  refine (mul_le_mul_of_nonneg_left (w.adj_cap s z x) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right u t.le) v) (by positivity)).trans (le_of_eq ?_)
  ring

theorem tree_moment (s : Scale A.card) (d : ℕ) (z y : ZMod p)
    {a : Page (ZMod p)} (v : w.Valid a)
    (small : a.S.card + slots (len A.card) d ≤ slots (len A.card) 3)
    (b : Bool) {x} (hx : x ∈ w.T.D) :
    (w.tree (len A.card) d a b x).E (pot (stake A.card) z y) ≤
      (stake A.card)^(6*3^d) * pot (stake A.card) z y a := by
  let h := len A.card
  let f := pot (stake A.card) z y
  have tp := stake_pos s
  induction d generalizing a b x with
  | zero =>
    rw [tree,pow_zero,mul_one]
    exact w.path_moment s z y (by simpa [slots] using small) b x
  | succ d ih =>
    rw [tree]
    rw [slots_succ _ d] at small
    let C := (stake A.card)^(6*3^d)
    have cp : 0 ≤ C := by unfold C; positivity
    have fa : 0 ≤ f a := pow_nonneg tp.le _
    apply w.draw_le (by exact mul_nonneg (by positivity) fa)
    intro j r
    obtain ⟨_,hj,hn,hl⟩ := w.labels r
    let u := w.tree h d a b (w.next x j)
    have a₀ := w.tree_exact (len_pos s) d v b hn
    have m : u.E f ≤ C*f a := ih v (by omega) b hn
    have upper : u.E (fun c => (w.tree h d c b (w.leaf x j)).E
        (fun e => (w.tree h d e (!b) j).E f)) ≤ u.E (fun c => C*(C*f c)) := by
      apply a₀.le
      intro c hc
      have m₁ := ih hc.valid (by have := hc.size; omega) b hl
      refine le_trans ?_ (mul_le_mul_of_nonneg_left m₁ cp)
      rw [← Law.scale]
      apply (w.tree_exact (len_pos s) d hc.valid b hl).le
      intro e he
      exact ih he.valid (by have := hc.size; have := he.size; omega) (!b) hj
    refine upper.trans ?_
    rw [Law.scale,Law.scale]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m cp) cp).trans (le_of_eq ?_)
    change C*(C*(C*f a)) = (stake A.card)^(6*3^(d+1)) * f a
    rw [pow_succ,← mul_assoc 6, pow_mul]
    change C*(C*(C*f a)) = C^3*f a
    ring

end Tab.Residual
end
#print axioms Tab.Residual.tree_moment

end Green27.Sparse

end

/- 58. Green27.WalkGood -/
section

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def overcharge (a : Page (ZMod p)) :=
  ∑ z ∈ w.T.D, ∑ y ∈ w.T.D, pot (stake A.card) z y a

theorem pay (s : Scale A.card) (a : Page (ZMod p)) :
    (if w.limited a then (0:ℝ) else stake A.card ^ cap) ≤ w.overcharge a := by
  have pos (z y) : 0 ≤ pot (stake A.card) z y a := pow_nonneg (stake_pos s).le _
  split
  · exact sum_nonneg fun z _ => sum_nonneg fun y _ => pos z y
  rename_i bad
  unfold limited at bad
  push Not at bad
  obtain ⟨z,hz,y,hy,fail⟩ := bad
  exact (pow_le_pow_right₀ (stake_one s) fail.le).trans
    ((single_le_sum (s:=w.T.D) (f:=fun t => pot (stake A.card) z t a) (fun _ _ => pos _ _) hy).trans
      (single_le_sum (f:=fun u => ∑ t ∈ w.T.D, pot (stake A.card) u t a)
        (fun _ _ => sum_nonneg fun _ _ => pos _ _) hz))

theorem pot_total (s : Scale A.card) {x} (hx : x ∈ w.T.D) :
    (w.tree (len A.card) 3 blank false x).E w.overcharge ≤
      (1/4)*(stake A.card)^cap := by
  let u := w.tree (len A.card) 3 blank false x
  have b (z y) : u.E (pot (stake A.card) z y) ≤ (stake A.card)^(6*3^3) := by
    simpa only [pot,blank,pow_zero,mul_one,u] using
      w.tree_moment s 3 z y w.init_valid (by simp [blank]) false hx
  have main : u.E w.overcharge ≤ (w.massN:ℝ)*((w.massN:ℝ)*stake A.card^(6*3^3)) := by
    unfold overcharge
    rw [u.sum]
    apply le_trans (sum_le_card_nsmul _ _ _ ?_)
    · simp only [nsmul_eq_mul]; exact le_rfl
    intro z _
    rw [u.sum]
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul w.T.D _ _ (fun y _ => b z y)
  refine main.trans ?_
  have m : Cost A.card w.massN 1 := ⟨Nat.cast_nonneg _,by
    rw [Real.rpow_one]; exact Nat.cast_le.mpr (w.bounds s).2⟩
  have t := (s.npow tExp).times (6*3^3) s
  have d := (s.const (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).prod (m.prod (m.prod t s) s) s
  have k := (d.up s (b:=tExp*↑cap) (by norm_num [cap,tExp,gap])).2
  rw [Real.rpow_mul_natCast s.pos.le] at k
  rw [one_div,le_inv_mul_iff₀ (by norm_num : (0:ℝ)<4)]
  exact k


theorem kept_mass {X : Type} (u : Law X) (P : X → Prop) [DecidablePred P] (F : X → ℝ)
    {t : ℝ} (tp : 0 < t) (g : 3/4 ≤ u.mass)
    (few : u.E F ≤ 1/4*t) (paid : ∀ a, (if P a then 0 else t) ≤ F a) :
    1/2 ≤ (u.bind (fun a => if P a then Law.single a else Law.dead)).mass := by
  let f := fun a => if P a then (1:ℝ) else 0
  have eq : (u.bind (fun a => if P a then Law.single a else Law.dead)).mass = u.E f := by
    change u.E (fun a => (if P a then Law.single a else Law.dead).E (fun _ => 1)) = _
    congr 1
    funext a
    dsimp only [f]
    split <;> rfl
  rw [eq]
  have h : u.E (fun a => t*(1-f a)) ≤ 1/4*t := by
    refine le_trans (u.mono ?_) few
    intro a
    refine le_trans ?_ (paid a)
    unfold f
    split <;> simp
  rw [u.scale,u.sub,mul_comm (1/4:ℝ)] at h
  have bound := le_of_mul_le_mul_left h tp
  unfold Law.mass at g
  linarith only [g,bound]

theorem good_mass (s : Scale A.card) {x} (hx : x ∈ w.roots) :
    1/2 ≤ (w.sample (len A.card) x).mass :=
  kept_mass (w.tree (len A.card) 3 blank false x) w.limited w.overcharge
    (pow_pos (stake_pos s) cap) (w.raw_mass s hx) (w.pot_total s (mem_filter.mp hx).1)
    (w.pay s)

end Tab.Residual
end
#print axioms Tab.Residual.good_mass

end Green27.Sparse

end

/- 59. Green27.WeightRows -/
section

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def spike (T : Finset (ZMod p)) (g : ℝ) (y : ZMod p) := if y ∈ T then g else 0
def weight (T : Finset (ZMod p)) (g : ℝ) (y : ZMod p) := 1 + spike T g y
def extra (T : Finset (ZMod p)) (g : ℝ) (e : ZMod p × ZMod p) :=
  weight T g e.2 * weight T g (w.tail e) - 1
def bump (T : Finset (ZMod p)) (g : ℝ) (f : ZMod p → ℝ) (x : ZMod p) :=
  w.draw x (fun j => w.extra T g (x,j)*f (w.next x j))
def leak (T : Finset (ZMod p)) (g : ℝ) (x : ZMod p) :=
  w.draw x (fun j => w.extra T g (x,j))

variable {T : Finset (ZMod p)} {g : ℝ}
theorem spike_pos (hg : 0 ≤ g) (T : Finset (ZMod p)) (y) : 0 ≤ spike T g y := by
  unfold spike; split <;> first | assumption | norm_num
theorem weight_ge (hg : 0 ≤ g) (T : Finset (ZMod p)) (y) : 1 ≤ weight T g y :=
  le_add_of_nonneg_right (spike_pos hg _ _)
theorem extra_pos (hg : 0 ≤ g) (T : Finset (ZMod p)) (e) : 0 ≤ w.extra T g e :=
  sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le (weight_ge hg _ _) (weight_ge hg _ _))
theorem leak_pos (hg : 0 ≤ g) (T : Finset (ZMod p)) (x) : 0 ≤ w.leak T g x :=
  w.draw_pos fun _ _ => w.extra_pos hg _ _
theorem bump_pos (hg : 0 ≤ g) (T : Finset (ZMod p)) {f : ZMod p → ℝ}
    (hf : ∀ y, 0 ≤ f y) (x) : 0 ≤ w.bump T g f x :=
  w.draw_pos fun _ _ => mul_nonneg (w.extra_pos hg _ _) (hf _)

theorem sum_extra (hg : 0 ≤ g) (T : Finset (ZMod p)) (F : Finset (ZMod p × ZMod p)) :
    ∑ e ∈ F, w.extra T g e ≤
      2*g*((F.filter fun e => ¬Disjoint (w.ends e) T).card:ℝ) +
      g^2*((F.filter fun e => e.2 ∈ T ∧ w.tail e ∈ T).card:ℝ) := by
  have c (P : ZMod p × ZMod p → Prop) [DecidablePred P] (a : ℝ) :
      a*((F.filter P).card:ℝ) = ∑ e ∈ F, if P e then a else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rw [c,c,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  have u : ¬Disjoint (w.ends e) T ↔ e.2 ∈ T ∨ w.tail e ∈ T := by
    simp [ends,disjoint_insert_left]
    tauto
  unfold extra weight spike
  by_cases h : e.2 ∈ T <;> by_cases k : w.tail e ∈ T <;>
    simp only [u,h,k,or_true,true_or,false_or,and_true,true_and,and_false,false_and,
      ite_true,ite_false] <;> nlinarith

theorem leak_graph (hg : 0 ≤ g) (T : Finset (ZMod p)) (x) :
    w.leak T g x ≤ (∑ e ∈ w.graph x, w.extra T g e)/w.massN := by
  let U := (w.users x).image (Prod.mk x)
  have sub : U ⊆ w.graph x := by
    intro e he
    obtain ⟨j,h,rfl⟩ := mem_image.mp he
    exact mem_filter.mpr ⟨w.user.mp h,Or.inl rfl⟩
  have b : ∑ e ∈ U, w.extra T g e ≤ ∑ e ∈ w.graph x, w.extra T g e :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => w.extra_pos hg _ _)
  unfold U at b
  rw [sum_image (fun _ _ _ _ a => congrArg Prod.snd a)] at b
  exact div_le_div_of_nonneg_right b (by positivity)

theorem bump_total (hg : 0 ≤ g) {f : ZMod p → ℝ} (hf : ∀ y, 0 ≤ f y)
    {ρ : ℝ} (bound : ∀ y, (∑ e ∈ w.graph y, w.extra T g e)/w.massN ≤ ρ) :
    ∑ x, w.bump T g f x ≤ ρ*∑ y, f y := by
  let nextOf := fun e : ZMod p × ZMod p => w.next e.1 e.2
  unfold bump
  rw [w.row_sum (fun e => w.extra T g e*f (nextOf e)),
      ← sum_fiberwise w.rows nextOf,sum_div,mul_sum]
  apply sum_le_sum
  intro y _
  let F := w.rows.filter fun e => nextOf e=y
  have sub : F ⊆ w.graph y := by
    intro e h
    obtain ⟨a,b⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨a,Or.inr b⟩
  have b := sum_le_sum_of_subset_of_nonneg (f:=w.extra T g) sub (fun _ _ _ => w.extra_pos hg _ _)
  have e : (∑ i ∈ F, w.extra T g i*f (nextOf i)) =
      ∑ i ∈ F, w.extra T g i*f y := by
    apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
  rw [e,← sum_mul,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right b (by positivity)).trans
    (bound y)) (hf y)

end Tab.Residual
end
#print axioms Tab.Residual.sum_extra
#print axioms Tab.Residual.bump_total

end Green27.Sparse

end

/- 60. Green27.WeightNorm -/
section

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def rho : ℝ := Real.exp (-(3000/beta))/14
def eta : ℝ := rho/(2*((edgeCap:ℝ)+1))
def gamma := eta * Real.sqrt w.massN

theorem rho_pos : 0 < rho := by unfold rho; positivity
theorem rho_lt : 14*rho ≤ 1 := by
  have b : Real.exp (-(3000/beta)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num [beta])
  unfold rho
  linarith
theorem eta_pos : 0 < eta := by
  have := rho_pos
  unfold eta
  positivity
theorem eta_small : 2*eta*((edgeCap:ℝ)+1) = rho := by
  unfold eta
  have k : (0:ℝ)<(edgeCap:ℝ)+1 := by positivity
  field_simp
theorem eta_two : 2*eta ≤ rho := by
  linarith only [eta_small, mul_nonneg eta_pos.le (Nat.cast_nonneg edgeCap (α:=ℝ))]
theorem eta_le : eta ≤ 1 := by linarith [eta_two,rho_lt]
theorem gamma_pos : 0 < w.gamma := mul_pos eta_pos
  (Real.sqrt_pos_of_pos (by exact_mod_cast w.size_pos))

theorem gamma_sq : w.gamma^2 = eta^2*w.massN := by
  rw [gamma,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
theorem gamma_le : w.gamma^2 ≤ w.massN := by
  rw [w.gamma_sq]
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀ eta_pos.le eta_le)
theorem gamma_exp (s : Scale A.card) : Cost A.card w.gamma (1/2) := by
  refine ⟨w.gamma_pos.le,?_⟩
  rw [← Real.sqrt_eq_rpow]
  exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) eta_le).trans
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr (w.bounds s).2))

structure SparseSet (T : Finset (ZMod p)) : Prop where
  size : T.card ≤ slots (len A.card) 3
  edge : ∀ z, w.span z T ≤ edgeCap

theorem thinT (s : Scale A.card) {T} (ok : w.SparseSet T) :
    Cost A.card T.card (9*gap) := (slot_cost s).smaller (Nat.cast_nonneg _) (Nat.cast_le.mpr ok.size)

theorem piece (s : Scale A.card) {T} (ok : w.SparseSet T) (z : ZMod p) :
    (∑ e ∈ w.graph z, w.extra T w.gamma e)/w.massN ≤ rho := by
  let H := ((w.graph z).filter fun e => ¬Disjoint (w.ends e) T).card
  have u : (H:ℝ) ≤ (T.card:ℝ) * deg A.card := by exact_mod_cast w.cap_touch z T
  have v := ((w.thinT s ok).prod (degree_cost s) s).smaller (Nat.cast_nonneg _) u
  have m : Cost A.card (Real.sqrt w.massN) (1/2) := by
    refine ⟨Real.sqrt_nonneg _,?_⟩
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (Nat.cast_le.mpr (w.bounds s).2)
  have p : 2 * Real.sqrt w.massN * H ≤ (w.massN:ℝ) :=
    (((((s.const (by norm_num : (0:ℝ)≤2) (by norm_num)).prod m s).prod v s).up s
      (b:=1-2*beta) (by norm_num [gap,beta])).2.trans (w.bounds s).1)
  rw [div_le_iff₀ (by exact_mod_cast w.size_pos)]
  refine (w.sum_extra w.gamma_pos.le _ _).trans ?_
  change 2*w.gamma*H + w.gamma^2*w.span z T ≤ _
  have u₁ : 2*w.gamma*H ≤ eta*w.massN := by
    unfold gamma
    linarith only [mul_le_mul_of_nonneg_left p eta_pos.le]
  have u₂ : w.gamma^2*w.span z T ≤ eta*w.massN*(edgeCap:ℝ) := by
    rw [w.gamma_sq]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_of_le_one eta_pos.le eta_le
      (by decide : (2:ℕ) ≠ 0)) (Nat.cast_nonneg _)) (Nat.cast_le.mpr (ok.edge z))
      (Nat.cast_nonneg _) (mul_nonneg eta_pos.le (Nat.cast_nonneg _))
  have t := congrArg (fun x : ℝ => x * w.massN) eta_small
  linarith only [u₁,u₂,t,mul_nonneg rho_pos.le (Nat.cast_nonneg w.massN (α:=ℝ))]

end Tab.Residual
end
#print axioms Tab.Residual.piece

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
theorem leak_bound (s : Scale A.card) {T} (ok : w.SparseSet T) (x) :
    w.leak T w.gamma x ≤ rho :=
  (w.leak_graph w.gamma_pos.le T x).trans (w.piece s ok x)

def lExp : ℝ := 0.50000000006

theorem leak_total (s : Scale A.card) {T} (ok : w.SparseSet T) :
    Cost A.card (∑ x, w.leak T w.gamma x) lExp := by
  refine ⟨sum_nonneg (fun x _ => w.leak_pos w.gamma_pos.le T x),?_⟩
  unfold leak
  rw [w.row_sum (w.extra T w.gamma),div_le_iff₀ (by exact_mod_cast w.size_pos)]
  refine (w.sum_extra w.gamma_pos.le _ _).trans ?_
  have h : ((w.rows.filter fun e => ¬Disjoint (w.ends e) T).card:ℝ) ≤
      T.card*(9*w.massN:ℝ) := by exact_mod_cast w.global_touch T
  have k := add_le_add
    (mul_le_mul_of_nonneg_left h (show 0 ≤ 2*w.gamma by have := w.gamma_pos; positivity))
    (mul_le_mul w.gamma_le (w.global_span s T) (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  refine k.trans ?_
  have c := w.thinT s ok
  have a := ((s.const (by norm_num : (0:ℝ) ≤ 18) (by norm_num)).prod
    (w.gamma_exp s) s).prod c s
  have b := (c.times 2 s).prod (s.npow entryExp) s
  have d := (a.sum b s (d:=lExp) (by norm_num [gap,lExp])
    (by norm_num [gap,lExp,entryExp])).2
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right d (Nat.cast_nonneg w.massN))

theorem spike_total (s : Scale A.card) {T} (ok : w.SparseSet T) :
    Cost A.card (∑ x, spike T w.gamma x) lExp := by
  unfold spike
  rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
  exact ((w.thinT s ok).prod (w.gamma_exp s) s).up s (by norm_num [lExp,gap])

theorem bump_le (s : Scale A.card) {T} (ok : w.SparseSet T) {f : ZMod p → ℝ} {u : ℝ}
    (p : 0 ≤ u) (hf : ∀ y, f y ≤ u) (x) :
    w.bump T w.gamma f x ≤ rho*u := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (w.leak_bound s ok x) p)
  unfold leak
  rw [mul_comm,← draw_mul]
  apply w.draw_mono
  intro j _
  rw [mul_comm u]
  exact mul_le_mul_of_nonneg_left (hf _) (w.extra_pos w.gamma_pos.le _ _)

end Tab.Residual
end
#print axioms Tab.Residual.leak_total
#print axioms Tab.Residual.spike_total
#print axioms Tab.Residual.bump_le

end Green27.Sparse

end

/- 61. Green27.WeightCost -/
section

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def excess (T : Finset (ZMod p)) : ℕ → ZMod p → ℝ
  | 0 => spike T w.gamma
  | k+1 => fun x => w.leak T w.gamma x + w.move (excess T k) x +
    w.bump T w.gamma (excess T k) x

theorem excess_pos (T) (k : ℕ) (x) : 0 ≤ w.excess T k x := by
  induction k generalizing x with
  | zero => exact spike_pos w.gamma_pos.le _ _
  | succ k ih =>
    rw [excess]
    exact add_nonneg (add_nonneg (w.leak_pos w.gamma_pos.le _ _) (w.move_pos ih x))
      (w.bump_pos w.gamma_pos.le _ ih x)

theorem excess_total (s : Scale A.card) {T} (ok : w.SparseSet T) (k : ℕ) :
    ∑ x, w.excess T k x ≤ 10^k * (A.card:ℝ)^lExp * 2 := by
  let N := (A.card:ℝ)^lExp
  have n : 0 ≤ N := Real.rpow_nonneg s.pos.le _
  induction k with
  | zero =>
    rw [excess,pow_zero,one_mul]
    linarith only [(w.spike_total s ok).2,(w.spike_total s ok).1]
  | succ k ih =>
    simp only [excess,sum_add_distrib]
    have u := w.excess_pos T k
    have a := (sum_le_sum (s:=univ) (fun x _ => w.move_major u x)).trans (w.major_total u)
    have b := w.bump_total w.gamma_pos.le u (w.piece s ok)
    have d : rho ≤ 1/2 := by linarith [rho_lt]
    have e := mul_le_mul_of_nonneg_right d (sum_nonneg (s:=univ) (fun x _ => u x))
    have f : (A.card:ℝ)^lExp ≤ 10^k*(A.card:ℝ)^lExp :=
      le_mul_of_one_le_left n (one_le_pow₀ (by norm_num))
    rw [pow_succ]
    linarith only [a,b,e,ih,f,(w.leak_total s ok).2]

def smoothExp : ℝ := -0.0000000004
def slack (n : ℕ) := (n:ℝ)^smoothExp
theorem slack_pos (n : ℕ) : 0 ≤ slack n := Real.rpow_nonneg (Nat.cast_nonneg _) _
theorem slack_small {n : ℕ} (s : Scale n) : slack n ≤ 1/2 := by
  have e := ((s.npow smoothExp).prod (s.const (by norm_num : (0:ℝ) ≤ 2) (by norm_num)) s).up s
    (b:=0) (by norm_num [smoothExp,gap])
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  simpa [slack] using e.2

theorem smooth_all (s : Scale A.card) {T} (ok : w.SparseSet T) {k : ℕ}
    (le : k ≤ len A.card) :
    (A.card:ℝ)^(-0.5000000005:ℝ)*(∑ x, w.excess T k x) ≤ slack A.card := by
  have a := (ten_growth s).smaller (show 0 ≤ (10:ℝ)^k by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega))
  have b := ((a.prod (s.npow lExp) s).prod (s.const (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num)) s).smaller (sum_nonneg (s:=univ) (fun i _ => w.excess_pos T k i))
      (w.excess_total s ok k)
  exact (((s.npow (-0.5000000005)).prod b s).up s (b:=smoothExp)
    (by norm_num [smoothExp,lExp,gap,beta])).2

theorem excess_spread (s : Scale A.card) {T} (ok : w.SparseSet T) (x) :
    w.major (w.major (w.major (w.excess T (len A.card)))) x ≤ slack A.card :=
  (w.major_smooth s (w.excess_pos _ _) x).trans (w.smooth_all s ok le_rfl)

theorem excess_rec (s : Scale A.card) {T} (ok : w.SparseSet T) {k : ℕ}
    {f : ZMod p → ℝ} {a : ℝ} (p : 0 ≤ a) (b : ∀ y, w.excess T k y ≤ f y + a)
    {u : ℝ} (up : 0 ≤ u) (c : ∀ y, w.excess T k y ≤ u) (x) :
    w.excess T (k+1) x ≤ w.move f x + (a + rho + rho*u) := by
  have e : w.move (w.excess T k) x ≤ w.move f x + a := by
    have r := w.draw_mono (x:=x) (f:=fun j => w.excess T k (w.next x j))
      (g:=fun j => f (w.next x j) + a) (fun j _ => b _)
    rw [draw_add] at r
    exact r.trans (add_le_add le_rfl (w.draw_le p (fun _ _ => le_rfl)))
  rw [excess]
  linarith only [w.leak_bound s ok x,e,w.bump_le s ok up c x]

end Tab.Residual
end
#print axioms Tab.Residual.excess_total
#print axioms Tab.Residual.excess_spread

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
theorem excess_step (s : Scale A.card) {T} (ok : w.SparseSet T) {k : ℕ}
    {u : ℝ} (p : 0 ≤ u) (b : ∀ y, w.excess T k y ≤ u) (x) :
    w.excess T (k+1) x ≤ 2*u+1 := by
  have m : w.move (w.excess T k) x ≤ u := w.draw_le p (fun j _ => b _)
  rw [excess]
  have q : rho ≤ 1 := by linarith [rho_lt]
  linarith only [w.leak_bound s ok x,m,w.bump_le s ok p b x,q,mul_le_mul_of_nonneg_right q p]

theorem excess_three (s : Scale A.card) {T} (ok : w.SparseSet T) {k : ℕ}
    (le : k ≤ len A.card) {u : ℝ} (p : 0 ≤ u) (b : ∀ y, w.excess T k y ≤ u) (x) :
    w.excess T (k+3) x ≤ slack A.card + 7*rho*(1+u) := by
  have r := rho_pos
  have a : ∀ y, w.excess T k y ≤ w.excess T k y + 0 := fun _ => by simp
  have c := w.excess_rec s ok (by norm_num) a p b
  have d := w.excess_step s ok p b
  have e := w.excess_rec s ok (by positivity) c (by positivity) d
  have f := w.excess_step s ok (by positivity) d
  have g := w.excess_rec s ok (by positivity) e (by positivity) f x
  have z := (w.move_smooth s (w.excess_pos T k) x).trans (w.smooth_all s ok le)
  linarith only [g,z]

theorem excess_blocks (s : Scale A.card) {T} (ok : w.SparseSet T) {j : ℕ}
    (hj : 3*j ≤ len A.card) (x) :
    w.excess T (3*j) x ≤ 2+(7*rho)^j*w.gamma := by
  have r := rho_pos
  have g := w.gamma_pos
  induction j generalizing x with
  | zero =>
    rw [mul_zero,excess,pow_zero,one_mul]
    unfold spike
    split <;> linarith
  | succ j ih =>
    rw [Nat.mul_succ] at hj ⊢
    have le : 3*j ≤ len A.card := by omega
    have b := w.excess_three s ok le (by positivity) (ih le) x
    rw [pow_succ]
    linarith only [b,slack_small s,rho_lt]

theorem decay {n : ℕ} (s : Scale n) : (7*rho)^(period n)*(n:ℝ) ≤ 1 := by
  have b := (period_bound s).2.1
  have e : 7*rho ≤ Real.exp (-(3000/beta)) := by
    unfold rho
    linarith only [Real.exp_pos (-(3000/beta))]
  have c := pow_le_pow_left₀ (mul_nonneg (by norm_num) rho_pos.le) e (period n)
  refine (mul_le_mul_of_nonneg_right c s.pos.le).trans ?_
  rw [← Real.exp_nat_mul]
  conv_lhs => rhs; rw [← Real.exp_log s.pos]
  rw [← Real.exp_add,Real.exp_le_one_iff]
  norm_num [beta] at b ⊢
  linarith

theorem excess_bound (s : Scale A.card) {T} (ok : w.SparseSet T) (x) :
    w.excess T (len A.card) x ≤ 3 := by
  have h : w.gamma ≤ A.card := by
    simpa using ((w.gamma_exp s).up s (b:=1) (by norm_num)).2
  have a := w.excess_blocks s ok (j:=period A.card) le_rfl x
  have z := (mul_le_mul_of_nonneg_left h
    (pow_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 7) rho_pos.le) (period A.card))).trans (decay s)
  unfold len
  linarith only [a,z]

end Tab.Residual
end
#print axioms Tab.Residual.excess_three
#print axioms Tab.Residual.excess_bound

end Green27.Sparse

end

/- 62. Green27.WeightApply -/
section

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Law
variable {X : Type}
def plus (F : X → ℝ) (a t : X) := max (F t - F a) 0

def Within (u : Law X) (F : X → ℝ) (a : X) (b : ℝ) :=
  u.E (plus F a) ≤ b*F a

theorem Within.more {u : Law X} {F : X → ℝ} {a} {b c}
    (h : u.Within F a b) (p : 0 ≤ F a) (s : b ≤ c) :
    u.Within F a c := le_trans h (mul_le_mul_of_nonneg_right s p)

def chain (a b : ℝ) := b+(b+1)*a

theorem Within.join {u : Law X} {v : X → Law X} {F : X → ℝ} {x} {a b}
    (h : u.Within F x a) {P} (ok : u.Ensures P)
    (p : 0 ≤ F x) (q : 0 ≤ b) (k : ∀ y, P y → (v y).Within F y b) :
    (u.bind v).Within F x (chain a b) := by
  have r : (u.bind v).E (plus F x) ≤ u.E (fun y => b*F x + (b+1)*plus F x y) := by
    apply ok.le
    intro y good
    have d : 0 ≤ plus F x y := le_max_right _ _
    have c : (v y).E (plus F x) ≤ (v y).E (fun t => plus F y t + plus F x y) := by
      apply (v y).mono
      intro t
      have u₁ : F t - F y ≤ plus F y t := le_max_left _ _
      have u₂ : F y - F x ≤ plus F x y := le_max_left _ _
      exact max_le (by linarith) (add_nonneg (le_max_right _ _) d)
    rw [Law.add,Law.const] at c
    have m := mul_le_of_le_one_right d (show (v y).mass ≤ 1 from (v y).one)
    have n : F y - F x ≤ plus F x y := le_max_left _ _
    have j := mul_le_mul_of_nonneg_left n q
    have t := k y good
    unfold Within at t
    linarith only [m,c,t,j]
  rw [Law.add,Law.scale _ (b+1),Law.const] at r
  have m := mul_le_of_le_one_right (mul_nonneg q p) (show u.mass ≤ 1 from u.one)
  unfold Within at h ⊢
  unfold chain
  linarith only [r,m,mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ b+1)]
end Tab.Law
end

#print axioms Tab.Law.Within.join

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def payWt (T : Finset (ZMod p)) (a : Page (ZMod p)) := a.wt (weight T w.gamma)
theorem pay_ge (T : Finset (ZMod p)) (a : Page (ZMod p)) : 1 ≤ w.payWt T a :=
  one_le_prod (fun y _ => weight_ge w.gamma_pos.le T y)
theorem pay_pos (T) (a) : 0 ≤ w.payWt T a := le_trans zero_le_one (w.pay_ge T a)

theorem path_weight (T : Finset (ZMod p)) (k : ℕ) {a : Page (ZMod p)}
    (b : Bool) (x : ZMod p) (free : k=0 → x ∉ a.S) :
    (w.path k a b x).Within (w.payWt T) a (w.excess T k x) := by
  induction k generalizing a x with
  | zero =>
    rw [path,excess]
    change max (w.payWt T (stamp a b x) - w.payWt T a) 0 ≤ spike T w.gamma x * w.payWt T a
    have e : w.payWt T (stamp a b x) = (1+spike T w.gamma x)*w.payWt T a := by
      unfold payWt Page.wt
      exact prod_insert (free rfl)
    rw [e]
    exact max_le (le_of_eq (by ring)) (mul_nonneg (spike_pos w.gamma_pos.le _ _) (w.pay_pos _ _))
  | succ k ih =>
    have eq : w.excess T (k+1) x =
        w.draw x (fun j => Law.chain (w.extra T w.gamma (x,j))
          (w.excess T k (w.next x j))) := by
      rw [excess]
      unfold leak move bump
      dsimp only
      rw [← draw_add,← draw_add]
      congr 1
      funext
      unfold Law.chain
      ring
    unfold Law.Within
    rw [path_eval,eq,mul_comm _ (w.payWt T a),← draw_mul]
    apply w.draw_mono
    intro j r
    have e := w.extra_pos w.gamma_pos.le T (x,j)
    have m := w.excess_pos T k (w.next x j)
    have d := w.pay_pos T a
    split
    · unfold Law.chain; positivity
    rename_i no
    let c := w.ink a b x j
    have cost : (Law.single c).Within (w.payWt T) a (w.extra T w.gamma (x,j)) := by
      change max (w.payWt T c - w.payWt T a) 0 ≤ _
      have f : w.payWt T c = (1+w.extra T w.gamma (x,j))*w.payWt T a := by
        rw [show 1+w.extra T w.gamma (x,j) = weight T w.gamma j*
          weight T w.gamma (w.leaf x j) by unfold extra tail; simp]
        exact w.ink_weight b r no _
      rw [f]
      exact max_le (le_of_eq (by ring)) (mul_nonneg e d)
    have valid : (Law.single c).Ensures (fun y => y=c) := Law.single_aux (by rfl)
    have p := cost.join (v:=fun y => w.path k y b (w.next x j)) valid d m
      (by
        intro y hy
        subst y
        exact ih _ (fun _ => (w.clear r no).2.2))
    rw [mul_comm (w.payWt T a)]
    exact p

end Tab.Residual
end
#print axioms Tab.Residual.path_weight

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
def amp : ℕ → ℝ
  | 0 => 1
  | d+1 => (amp d * (9^d*3)+1)^2 * amp d
theorem amp_pos (d) : 0 ≤ amp d := by
  induction d with
  | zero => rw [amp]; norm_num
  | succ d ih => rw [amp]; positivity

def lifted (T : Finset (ZMod p)) : ℕ → ZMod p → ℝ
  | 0 => w.excess T (len A.card)
  | d+1 => w.major (lifted T d)

theorem lifted_pos (T) (d : ℕ) (x) : 0 ≤ w.lifted T d x := by
  induction d generalizing x with
  | zero => exact w.excess_pos _ _ x
  | succ d ih => exact w.major_pos ih x

theorem lifted_cap (s : Scale A.card) {T} (ok : w.SparseSet T) (d : ℕ) (x) :
    w.lifted T d x ≤ 9^d*3 := by
  induction d generalizing x with
  | zero => simpa [lifted] using w.excess_bound s ok x
  | succ d ih =>
    refine (w.major_mono (g:=fun _ => 9^d*3) ih x).trans ?_
    unfold major
    rw [← sum_mul,pow_succ']
    refine (mul_le_mul_of_nonneg_right (w.mat_row x) (by positivity)).trans (le_of_eq ?_)
    ring

theorem chain3 {B a b c : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) (r : 0 ≤ c)
    (hb : b ≤ B) (hc : c ≤ B) :
    Law.chain a (Law.chain b c) ≤ (B+1)^2*(a+b+c) := by
  have x : 0 ≤ B := r.trans hc
  have e : Law.chain b c + 1 ≤ (B+1)^2 := by
    have k := mul_le_mul (add_le_add_left hc 1) (add_le_add_left hb 1)
      (by linarith) (by linarith)
    unfold Law.chain; linarith
  have f : c+1 ≤ (B+1)^2 := by nlinarith
  have g := mul_le_mul_of_nonneg_right e p
  have h := mul_le_mul_of_nonneg_right f q
  have k := mul_le_mul_of_nonneg_right (show 1 ≤ (B+1)^2 by nlinarith) r
  unfold Law.chain at *
  linarith

theorem tree_weight (s : Scale A.card) {T} (ok : w.SparseSet T)
    (d : ℕ) {a : Page (ZMod p)} (v : w.Valid a) (b : Bool) {x} (hx : x ∈ w.T.D) :
    (w.tree (len A.card) d a b x).Within (w.payWt T) a (amp d*w.lifted T d x) := by
  induction d generalizing a b x with
  | zero =>
    rw [tree,lifted,amp,one_mul]
    exact w.path_weight _ _ _ _ (by have := len_pos s; omega)
  | succ d ih =>
    let L := w.lifted T d
    let D := amp d
    let B := D*(9^d*3)
    have dp : 0 ≤ D := amp_pos d
    have lp : ∀ y, 0 ≤ L y := w.lifted_pos T d
    have u (y) : 0 ≤ D*L y := mul_nonneg dp (lp _)
    have c (y) : D*L y ≤ B := mul_le_mul_of_nonneg_left (w.lifted_cap s ok d y) dp
    have p := w.pay_pos T a
    have z : amp (d+1)*w.full L x ≤ amp (d+1)*w.lifted T (d+1) x :=
      mul_le_mul_of_nonneg_left (w.full_major lp x) (amp_pos _)
    rw [tree]
    unfold Law.Within
    refine le_trans ?_ (mul_le_mul_of_nonneg_right z p)
    rw [mul_comm _ (w.payWt T a)]
    unfold full
    rw [← draw_mul,← draw_mul]
    apply w.draw_mono
    intro j r
    obtain ⟨_,hj,hn,hl⟩ := w.labels r
    have c₃ : 0 ≤ Law.chain (D*L (w.leaf x j)) (D*L j) :=
      add_nonneg (u _) (mul_nonneg (add_nonneg (u _) zero_le_one) (u _))
    have e := (ih v b hn).join
      (v:=fun a₁ => (w.tree (len A.card) d a₁ b (w.leaf x j)).bind
        (fun a₂ => w.tree (len A.card) d a₂ (!b) j))
      (w.tree_exact (len_pos s) d v b hn) p c₃
      (fun a₁ m => (ih m.valid b hl).join
        (w.tree_exact (len_pos s) d m.valid b hl) (w.pay_pos T _) (u j)
        (fun a₂ n => ih n.valid (!b) hj))
    rw [mul_comm (w.payWt T a)]
    apply e.more p
    have tri := chain3 (u (w.next x j)) (u (w.leaf x j)) (u j) (c _) (c _)
    refine tri.trans (le_of_eq ?_)
    rw [amp]
    unfold B D
    ring

end Tab.Residual
end
#print axioms Tab.Residual.tree_weight

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
theorem prune_est {X : Type} (u : Law X) (P : X → Prop) [DecidablePred P]
    (F : X → ℝ) (a : X) (h : F a = 1) {b} (k : u.Within F a b) :
    (u.bind (fun y => if P y then Law.single y else Law.dead)).E (fun y => F y - 1) ≤ b := by
  unfold Law.Within at k
  rw [h,mul_one] at k
  refine le_trans ?_ k
  change u.E (fun y => (if P y then Law.single y else Law.dead).E (fun i => F i - 1)) ≤ _
  apply u.mono
  intro i
  unfold Law.plus
  rw [h]
  split
  · exact le_max_left _ _
  exact le_max_right _ _

theorem sampled_weight (s : Scale A.card) {T} (ok : w.SparseSet T) {x} (hx : x ∈ w.T.D) :
    (w.sample (len A.card) x).E (fun a => w.payWt T a - 1) ≤ amp 3 * slack A.card := by
  let u := w.tree (len A.card) 3 blank false x
  have a := w.tree_weight s ok 3 w.init_valid false hx
  have e : w.payWt T blank = 1 := by simp [payWt,Page.wt,blank]
  have b : w.lifted T 3 x ≤ slack A.card := w.excess_spread s ok x
  exact (prune_est u w.limited (w.payWt T) blank e a).trans
    (mul_le_mul_of_nonneg_left b (amp_pos 3))

theorem wt_eq (T : Finset (ZMod p)) (a : Page (ZMod p)) :
    w.payWt T a = (1+w.gamma)^(a.S ∩ T).card := by
  have e (y : ZMod p) : weight T w.gamma y = if y ∈ T then 1+w.gamma else 1 := by
    by_cases h : y ∈ T <;> simp [weight,spike,h]
  unfold payWt Page.wt
  simp_rw [e]
  rw [prod_ite_mem,prod_const]

/-- Use the original law until after taking the nonnegative excess.
No conditional independence of the surviving paths is needed. -/
theorem intersection (s : Scale A.card) {T} (ok : w.SparseSet T) {x} (hx : x ∈ w.roots) :
    (w.sample (len A.card) x).E (fun a => (1+w.gamma)^(a.S ∩ T).card - 1) /
      (w.sample (len A.card) x).mass ≤ 2*amp 3 * slack A.card := by
  have m := w.good_mass s hx
  have p := amp_pos 3
  have h := slack_pos A.card
  simp_rw [← w.wt_eq]
  rw [div_le_iff₀ (by exact lt_of_lt_of_le (by norm_num) m)]
  refine (w.sampled_weight s ok (mem_filter.mp hx).1).trans ?_
  linarith only [mul_le_mul_of_nonneg_left m (mul_nonneg p h)]

end Tab.Residual
end
#print axioms Tab.Residual.sampled_weight
#print axioms Tab.Residual.intersection

end Green27.Sparse

end

/- 63. Green27.ObservePhase -/
section

namespace Green27.Sparse
open Finset

noncomputable section
namespace Observe
open scoped Classical ComplexConjugate
open Field
def circle (x : ℝ) : ℂ := Complex.exp (↑(2*Real.pi*x) * Complex.I)
theorem unit (x : ℝ) : ‖circle x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem circle_zero : circle 0 = 1 := by simp [circle]

theorem circle_add (x y : ℝ) : circle (x+y) = circle x * circle y := by
  simp only [circle,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem circle_int (j : ℤ) : circle j = 1 := by
  unfold circle
  rw [← Complex.exp_int_mul_two_pi_mul_I j]
  congr 1
  push_cast
  ring

variable {p : ℕ} [Fact p.Prime]
def chi (h x : ZMod p) := circle (phase h x)
theorem norm_chi (h x : ZMod p) : ‖chi h x‖ = 1 := unit _
theorem chi_zero (h : ZMod p) : chi h 0 = 1 := by simp [chi,phase,circle_zero]
theorem chi_sym (h x : ZMod p) : chi h x = chi x h := by
  unfold chi phase
  rw [mul_comm h x]

theorem chi_add (h x y : ZMod p) : chi h (x+y) = chi h x * chi h y := by
  by_cases z : h=0
  · simp [chi,phase,z,circle_zero]
  obtain ⟨j,e⟩ := (turn h z).add x y
  change phase h (x+y)=phase h x + phase h y + ↑j at e
  rw [chi,e,circle_add,circle_int,mul_one,circle_add]
  rfl

theorem chi_neg (h x : ZMod p) : chi h (-x) = conj (chi h x) := by
  apply mul_left_cancel₀ (show chi h x ≠ 0 by have := norm_chi h x; intro e; simp [e] at this)
  rw [← chi_add,add_neg_cancel,chi_zero,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_chi]
  simp

theorem chi_sum {I : Type} (h : ZMod p) (S : Finset I) (f : I → ZMod p) :
    chi h (∑ i ∈ S, f i) = ∏ i ∈ S, chi h (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [chi_zero]
  | @insert i S hi ih => rw [sum_insert hi,prod_insert hi,chi_add,ih]

end Observe
end
#print axioms Observe.chi_add
#print axioms Observe.chi_neg

noncomputable section
namespace Observe
open scoped Classical ComplexConjugate
open Field
theorem chord (s : ℝ) : ‖circle s - 1‖ = 2*|Real.sin (Real.pi*s)| := by
  let v : ℂ := ↑(Real.pi*s)*Complex.I
  have e : circle s = Complex.exp v * Complex.exp v := by
    rw [← Complex.exp_add,circle]
    congr 1
    unfold v
    push_cast
    ring
  have k : Complex.exp v * Complex.exp (-v) = 1 := by rw [← Complex.exp_add]; simp
  have d : circle s-1 = Complex.exp v * (Complex.exp v - Complex.exp (-v)) := by
    rw [mul_sub,k,e]
  have n : ‖Complex.exp v‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [d,norm_mul,n,one_mul,norm_sub_rev]
  have r := congrArg norm (Complex.ofReal_sin (Real.pi*s))
  rw [Complex.norm_real,Real.norm_eq_abs,Complex.sin,neg_mul,norm_div,norm_mul,
    Complex.norm_I,mul_one,show ‖(2:ℂ)‖ = 2 by norm_num] at r
  change |Real.sin (Real.pi*s)| = ‖Complex.exp (-v) - Complex.exp v‖/2 at r
  linarith

theorem chord_lower {s : ℝ} (h : |s| ≤ 1/2) : 4*|s| ≤ ‖circle s-1‖ := by
  rw [chord]
  have e : |Real.pi*s|=Real.pi*|s| := by rw [abs_mul,abs_of_pos Real.pi_pos]
  have b : |Real.pi*s| ≤ Real.pi/2 := by
    rw [e]; nlinarith [Real.pi_pos]
  have l := Real.mul_abs_le_abs_sin b
  rw [e,← mul_assoc,div_mul_cancel₀ _ Real.pi_pos.ne'] at l
  linarith

theorem chord_upper {s : ℝ} (h : |s| ≤ 1/10000) : ‖circle s-1‖ ≤ 1/256 := by
  rw [chord]
  have b : |Real.sin (Real.pi*s)| ≤ |Real.pi*s| := by
    rcases le_total 0 (Real.pi*s) with u|u
    · have e : Real.pi*s ≤ Real.pi := by nlinarith [Real.pi_pos,le_abs_self s]
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi u e),abs_of_nonneg u]
      exact Real.sin_le u
    have e : -(Real.pi*s) ≤ Real.pi := by nlinarith [Real.pi_pos,neg_le_abs s]
    have d := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr u) e
    rw [Real.sin_neg] at d
    rw [abs_of_nonpos (by linarith : Real.sin (Real.pi*s) ≤ 0),abs_of_nonpos u]
    linarith [Real.le_sin u]
  rw [abs_mul,abs_of_pos Real.pi_pos] at b
  nlinarith [Real.pi_lt_four,Real.pi_pos,abs_nonneg s]

variable {p : ℕ} [Fact p.Prime]
theorem close_phase {h k : ZMod p} (ne : h ≠ k) {x}
    (e : ‖chi h x-chi k x‖ ≤ 1/8) :
    |(turn (h-k) (sub_ne_zero.mpr ne)).f x| ≤ 1/32 := by
  have b := bounded (h-k) (sub_ne_zero.mpr ne) x
  change |phase (h-k) x| ≤ 1/2 at b
  have c := chord_lower b
  have eq : (chi (h-k) x-1)*chi k x = chi h x - chi k x := by
    rw [sub_mul,one_mul,chi_sym (h-k),chi_sym k,← chi_add,sub_add_cancel,chi_sym x h]
  have u := congrArg norm eq
  rw [norm_mul,norm_chi,mul_one] at u
  change 4*|phase (h-k) x| ≤ ‖chi (h-k) x-1‖ at c
  change |phase (h-k) x| ≤ 1/32
  linarith

end Observe
end
#print axioms Observe.chord_lower
#print axioms Observe.chord_upper
#print axioms Observe.close_phase

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
open Observe Field
def binN := w.height * bins A.card
def fine (h : ZMod p) := ∀ u ∈ w.M, |phase h u| ≤ 1/(w.binN:ℝ)

theorem bins_ok (s : Scale A.card) : 2 ≤ w.binN :=
  (bins_pos s).trans (Nat.le_mul_of_pos_left _ w.htpos)

theorem word_phase (s : Scale A.card) {h : ZMod p} (f : w.fine h) {z}
    (e : Word w.M (slots (len A.card) 3*w.height) z) : ‖chi h z-1‖ ≤ 1/256 := by
  by_cases ne : h = 0
  · simp [chi,ne,phase,circle_zero]
  have le : slots (len A.card) 3 ≤ A.card := by
    have a := ((slot_cost s).up s (b:=1) (by norm_num [gap])).2
    rw [Real.rpow_one] at a
    exact_mod_cast a
  have b : slots (len A.card) 3*w.height*10000 ≤ w.binN := by
    unfold binN bins
    refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity)))
    rw [mul_comm (slots _ _),mul_assoc,mul_comm _ (10000:ℕ)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le)
  have pos := Nat.mul_pos (slots_pos (len A.card) 3) w.htpos
  have m : (turn h ne).Small w.M (1/(slots (len A.card) 3*w.height*10000:ℕ)) := by
    intro u hu
    apply le_trans (f u hu)
    exact one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr b)
  apply chord_upper
  have t := (turn h ne).word (bounded h ne) pos (by norm_num) m e
  norm_num at t
  exact t

end Tab.Residual
end
#print axioms Tab.Residual.word_phase

end Green27.Sparse

end

/- 64. Green27.ObserveModel -/
section

namespace Green27.Sparse
open Finset

noncomputable section
namespace Observe
open scoped Classical ComplexConjugate
open Field
abbrev Pattern (G : Type) := Finset G × Finset G

def flip (neg : Prop) [Decidable neg] (x : ℂ) := if neg then conj x else x
theorem norm_flip (P : Prop) [Decidable P] (x : ℂ) : ‖flip P x‖ = ‖x‖ := by
  by_cases h : P <;> simp [flip,h]

variable {G : Type} [Fintype G] [DecidableEq G]
def symbol (a : Pattern G) (y : G) (z : ℂ) :=
  if y ∈ a.1 then flip (y ∈ a.2) z else 1
def decode (a : Pattern G) (Z : G → ℂ) := ∏ y, symbol a y (Z y)
theorem decode_restrict (a : Pattern G) (Z : G → ℂ) :
    decode a Z = ∏ y ∈ a.1, flip (y ∈ a.2) (Z y) := by
  unfold decode symbol
  rw [prod_ite_mem,univ_inter]
theorem symbol_unit (a : Pattern G) (y : G) {x : ℂ} (u : ‖x‖=1) :
    ‖symbol a y x‖ = 1 := by unfold symbol; split <;> simp [norm_flip,u]

structure Family (D : Finset G) (g v : ℝ) (q : Pattern G → ℝ) : Prop where
  pos : ∀ a, 0 ≤ q a
  one : ∑ a, q a = 1
  sub : ∀ a, q a ≠ 0 → a.1 ⊆ D
  moment : ∀ a, q a ≠ 0 → ∑ b, q b*((1+g)^(b.1 ∩ a.1).card - 1) ≤ v

variable {p : ℕ} [Fact p.Prime]
theorem chi_decode (a : Pattern (ZMod p)) (h : ZMod p) :
    decode a (chi h) = chi h (Tab.Residual.sumSigns a.1 a.2) := by
  rw [decode_restrict,Tab.Residual.sumSigns,chi_sum]
  apply prod_congr rfl
  intro i _
  by_cases t : i ∈ a.2 <;> simp [flip,t,chi_neg]

theorem factored (h x z : ZMod p) :
    ‖chi h z-chi h x‖ = ‖chi h (x-z)-1‖ := by
  have q : (chi h (x-z)-1)*chi h z = chi h x-chi h z := by
    rw [sub_mul,one_mul,← chi_add,sub_add_cancel]
  rw [norm_sub_rev,← q,norm_mul,norm_chi,mul_one]

end Observe
end
#print axioms Observe.chi_decode

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
open Observe

def push (a : Page (ZMod p)) : Pattern (ZMod p) := (a.S,a.neg)
def prob (x : ZMod p) (d : Pattern (ZMod p)) :=
  let u := w.sample (len A.card) x
  u.E (fun a => if push a=d then 1 else 0) / u.mass

theorem prob_pos (x) (d) : 0 ≤ w.prob x d := by
  unfold prob
  exact div_nonneg (Law.pos _ (fun _ => by split <;> norm_num)) (Law.mass_pos _)

theorem prob_sum (x) (f : Pattern (ZMod p) → ℝ) :
    (∑ d, w.prob x d * f d) =
      (w.sample (len A.card) x).E (fun a => f (push a)) / (w.sample (len A.card) x).mass := by
  let u := w.sample (len A.card) x
  have e (d) : w.prob x d * f d =
      u.E (fun a => if push a=d then f d else 0) / u.mass := by
    unfold prob
    dsimp only
    rw [div_mul_eq_mul_div,mul_comm,← Law.scale]
    simp only [mul_ite,mul_one,mul_zero,u]
  simp_rw [e]
  rw [← sum_div,← u.sum]
  simp [u]

theorem prob_good (s : Scale A.card) {x} (hx : x ∈ w.roots)
    {d} (pos : w.prob x d ≠ 0) :
    ∃ a, w.Good (len A.card) x a ∧ push a=d := by
  by_contra! none
  apply pos
  let u := w.sample (len A.card) x
  have t : u.Ensures (w.Good (len A.card) x) :=
    w.sample_exact (len_pos s) (mem_filter.mp hx).1
  have e : u.E (fun a => if push a=d then 1 else 0) = u.E (fun _ => 0) :=
    t.eq (fun a ha => if_neg (none a ha))
  change u.E _ / u.mass = 0
  rw [e,u.zero,zero_div]

def varCap (n : ℕ) := 2*amp 3*slack n

theorem family (s : Scale A.card) {x} (hx : x ∈ w.roots) :
    Family w.T.D w.gamma (varCap A.card) (w.prob x) := by
  have mp : 0 < (w.sample (len A.card) x).mass :=
    lt_of_lt_of_le (by norm_num) (w.good_mass s hx)
  refine ⟨w.prob_pos x,?_,?_,?_⟩
  · have e := w.prob_sum x (fun _ => 1)
    simp only [mul_one] at e
    exact e.trans (div_self mp.ne')
  · intro d hd
    obtain ⟨a,h,rfl⟩ := w.prob_good s hx hd
    exact h.1
  intro d hd
  obtain ⟨a,h,rfl⟩ := w.prob_good s hx hd
  rw [w.prob_sum x (fun b => (1+w.gamma)^(b.1 ∩ (push a).1).card - 1)]
  exact w.intersection s (T:=a.S) ⟨h.2.2.1,h.2.2.2.1⟩ hx

theorem accuracy (s : Scale A.card) {x} (hx : x ∈ w.roots)
    {d} (pos : w.prob x d ≠ 0) {h : ZMod p} (f : w.fine h) :
    ‖decode d (chi h) - chi h x‖ ≤ 1/256 := by
  obtain ⟨a,g,rfl⟩ := w.prob_good s hx pos
  rw [chi_decode,factored]
  exact w.word_phase s f g.2.2.2.2

end Tab.Residual
end
#print axioms Tab.Residual.family
#print axioms Tab.Residual.accuracy

end Green27.Sparse

end

/- 65. Green27.ObservePoint -/
section

namespace Green27.Sparse
open Finset

noncomputable section
namespace Observe
open scoped Classical ComplexConjugate
open Field
/-- A five point law. Zero is the common observation. The four other
values have total probability 8/g and encode the two signed coordinates. -/
abbrev Letter := Fin 5

def val (g : ℝ) : Letter → ℂ :=
  ![0, ↑g/4, -(↑g/4), (↑g/4)*Complex.I, -((↑g/4)*Complex.I)]
def density (g : ℝ) (z : ℂ) : Letter → ℝ :=
  ![1-8/g, 2*(1+z.re)/g, 2*(1-z.re)/g, 2*(1+z.im)/g, 2*(1-z.im)/g]
def env (g : ℝ) (i : Letter) := if i=0 then 1 else 4/g

variable {g : ℝ} {z : ℂ}
theorem draw_bounds (hg : 8 ≤ g) (u : ‖z‖=1) (i : Letter) :
    0 ≤ density g z i ∧ density g z i ≤ env g i := by
  have p : 0 < g := by linarith
  have x := abs_le.mp ((Complex.abs_re_le_norm z).trans u.le)
  have y := abs_le.mp ((Complex.abs_im_le_norm z).trans u.le)
  fin_cases i <;> norm_num [density,env] <;> constructor <;> field_simp <;> linarith

theorem env_sum (g : ℝ) : ∑ i, env g i = 1+16/g := by
  rw [Fin.sum_univ_five]
  change 1+4/g+4/g+4/g+4/g = _
  ring

theorem density_sum (g : ℝ) (z : ℂ) : ∑ i, density g z i = 1 := by
  rw [Fin.sum_univ_five]
  change 1-8/g + 2*(1+z.re)/g + 2*(1-z.re)/g + 2*(1+z.im)/g + 2*(1-z.im)/g = _
  ring

theorem first (hg : 8 ≤ g) (z : ℂ) : ∑ i, ↑(density g z i)*val g i = z := by
  have p : 0 < g := by linarith
  have q : (g:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  rw [Fin.sum_univ_five]
  change (↑(1-8/g):ℂ)*0 + ↑(2*(1+z.re)/g) * (↑g/4) + ↑(2*(1-z.re)/g)*(-(↑g/4)) +
    ↑(2*(1+z.im)/g)*((↑g/4)*Complex.I) + ↑(2*(1-z.im)/g)*(-((↑g/4)*Complex.I)) = _
  push_cast
  apply Eq.trans _ (Complex.re_add_im z)
  field_simp
  ring

theorem second (hg : 8 ≤ g) (z : ℂ) : ∑ i, density g z i*‖val g i‖^2 = g/2 := by
  have p : 0 < g := by linarith
  rw [Fin.sum_univ_five]
  change (1-8/g)*‖(0:ℂ)‖^2 + 2*(1+z.re)/g * ‖(↑g/4:ℂ)‖^2 +
    2*(1-z.re)/g * ‖-(↑g/4:ℂ)‖^2 + 2*(1+z.im)/g * ‖(↑g/4)*Complex.I‖^2 +
    2*(1-z.im)/g * ‖-((↑g/4)*Complex.I)‖^2 = _
  norm_num [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos p,Complex.norm_I]
  field_simp
  ring

variable {G : Type} [Fintype G] [DecidableEq G]
def law (D : Finset G) (g : ℝ) (Z : G → ℂ) (y : G) (i : Letter) :=
  if y ∈ D then density g (Z y) i else if i=0 then 1 else 0
def cover (D : Finset G) (g : ℝ) (y : G) (i : Letter) :=
  if y ∈ D then env g i else if i=0 then 1 else 0

theorem law_sum (D : Finset G) (Z : G → ℂ) (g : ℝ) (y : G) :
    ∑ i, law D g Z y i = 1 := by
  by_cases h : y ∈ D <;> simp [law,h,density_sum]
theorem law_bounds (D : Finset G) (hg : 8 ≤ g) {Z : G → ℂ} (u : ∀ y, ‖Z y‖=1)
    (y : G) (i : Letter) : 0 ≤ law D g Z y i ∧ law D g Z y i ≤ cover D g y i := by
  by_cases h : y ∈ D
  · simpa only [law,cover,if_pos h] using draw_bounds hg (u y) i
  simp only [law,cover,if_neg h]
  split <;> norm_num

end Observe
end
#print axioms Observe.draw_bounds
#print axioms Observe.first
#print axioms Observe.second

noncomputable section
namespace Observe
open scoped Classical ComplexConjugate
open Field
variable {G : Type} [Fintype G] [DecidableEq G] {D : Finset G}
  {Z : G → ℂ} {g : ℝ} {a b : Pattern G}

theorem letter_mean (hg : 8 ≤ g) (ha : a.1 ⊆ D)
    (Z : G → ℂ) (y : G) :
    ∑ i, (↑(law D g Z y i):ℂ)*symbol a y (val g i) = symbol a y (Z y) := by
  by_cases m : y ∈ a.1
  · simp only [law,if_pos (ha m),symbol,if_pos m,flip]
    by_cases neg : y ∈ a.2
    · simp only [if_pos neg]
      have h := congrArg conj (first hg (Z y))
      simpa only [map_sum,map_mul,Complex.conj_ofReal] using h
    simp only [if_neg neg]
    exact first hg (Z y)
  simp only [symbol,if_neg m,mul_one,← Complex.ofReal_sum,law_sum,Complex.ofReal_one]

def coord (D : Finset G) (g : ℝ) (Z : G → ℂ) (a b : Pattern G) (y : G) : ℂ :=
  ∑ i, (↑(law D g Z y i):ℂ)*(symbol a y (val g i) * conj (symbol b y (val g i)))

theorem coord_small (hg : 8 ≤ g) (u : ∀ y, ‖Z y‖=1) (ha : a.1 ⊆ D) (hb : b.1 ⊆ D)
    (y : G) :
    ‖coord D g Z a b y - symbol a y (Z y)*conj (symbol b y (Z y))‖ ≤
    (if y ∈ b.1 ∩ a.1 then 1+g else 1)-1 := by
  by_cases m : y ∈ b.1
  · by_cases n : y ∈ a.1
    · rw [if_pos (mem_inter.mpr ⟨m,n⟩)]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul,Complex.norm_conj,symbol_unit _ _ (u y),symbol_unit _ _ (u y),mul_one]
      have h : ‖coord D g Z a b y‖ ≤ g/2 := by
        refine (norm_sum_le _ _).trans ?_
        rw [← second hg (Z y)]
        apply sum_le_sum
        intro i _
        rw [law,if_pos (ha n),norm_mul,Complex.norm_real,Real.norm_eq_abs,
            abs_of_nonneg (draw_bounds hg (u y) i).1,norm_mul,Complex.norm_conj]
        simp only [symbol,if_pos n,if_pos m,norm_flip,sq,le_refl]
      linarith
    have e := congrArg conj (letter_mean hg hb Z y)
    simp only [map_sum,map_mul,Complex.conj_ofReal] at e
    simp only [coord,symbol,if_neg n,one_mul]
    simp only [symbol] at e
    rw [e,sub_self,norm_zero]
    simp [n]
  have h := letter_mean hg ha Z y
  simp only [coord,symbol,if_neg m,map_one,mul_one]
  simp only [symbol] at h
  rw [h,sub_self,norm_zero]
  simp [m]

end Observe
end
#print axioms Observe.letter_mean
#print axioms Observe.coord_small

end Green27.Sparse

end

/- 66. Green27.ObserveProduct -/
section

namespace Green27.Sparse
open Finset

noncomputable section
namespace Observe
open scoped Classical ComplexConjugate
open Field
theorem product_gap {I : Type} (S : Finset I) (C D : I → ℂ) (E : I → ℝ)
    (u : ∀ i, ‖D i‖ = 1) (r : ∀ i, ‖C i - D i‖ ≤ E i-1) :
    ‖(∏ i ∈ S, C i) - ∏ i ∈ S, D i‖ ≤ (∏ i ∈ S, E i)-1 := by
  have b (i) : ‖C i‖ ≤ E i := by
    have a := norm_add_le (C i-D i) (D i)
    rw [sub_add_cancel,u] at a
    linarith [r i]
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi,prod_insert hi]
    let c := ∏ j ∈ S, C j
    let d := ∏ j ∈ S, D j
    have p : ‖c‖ ≤ ∏ j ∈ S, E j := by
      unfold c; rw [norm_prod]
      exact prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => b _)
    have a := mul_le_mul (r i) p (norm_nonneg c) ((norm_nonneg _).trans (r i))
    change ‖C i*c - D i*d‖ ≤ _
    rw [show C i*c - D i*d = (C i-D i)*c + D i*(c-d) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,u,one_mul]
    change ‖c-d‖ ≤ _ at ih
    linarith only [ih,a]

abbrev Obs (G : Type) := G → Letter
variable {G : Type} [Fintype G] [DecidableEq G]
def dist (D : Finset G) (g : ℝ) (Z : G → ℂ) (o : Obs G) := ∏ y, law D g Z y (o y)
def envelope (D : Finset G) (g : ℝ) (o : Obs G) := ∏ y, cover D g y (o y)
def read (g : ℝ) (o : Obs G) (y : G) := val g (o y)

theorem dist_one (D : Finset G) (g : ℝ) (Z : G → ℂ) :
    ∑ o, dist D g Z o = 1 := by
  unfold dist
  rw [← Fintype.prod_sum (law D g Z)]
  simp [law_sum]

theorem env_total (D : Finset G) (g : ℝ) :
    ∑ o, envelope D g o = (1+16/g)^D.card := by
  have e (y) : ∑ i, cover D g y i = if y ∈ D then 1+16/g else 1 := by
    by_cases h : y ∈ D <;> simp [cover,h,env_sum]
  unfold envelope
  rw [← Fintype.prod_sum (cover D g)]
  simp_rw [e]
  rw [prod_ite_mem,univ_inter,prod_const]

variable {g : ℝ} {Z : G → ℂ} {D : Finset G}
theorem dist_le (D : Finset G) (hg : 8 ≤ g) (u : ∀ y, ‖Z y‖=1) (o : Obs G) :
    0 ≤ dist D g Z o ∧ dist D g Z o ≤ envelope D g o :=
  ⟨prod_nonneg (fun _ _ => (law_bounds D hg u _ _).1),
    prod_le_prod (fun _ _ => (law_bounds D hg u _ _).1) (fun _ _ => (law_bounds D hg u _ _).2)⟩

theorem factor (D : Finset G) (g : ℝ) (Z : G → ℂ) (f : G → Letter → ℂ) :
    (∑ o : Obs G, (↑(dist D g Z o):ℂ)*∏ y, f y (o y)) =
    ∏ y, ∑ i, (↑(law D g Z y i):ℂ)*f y i := by
  simp only [dist,Complex.ofReal_prod,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun y i => (↑(law D g Z y i):ℂ)*f y i)).symm

variable {a b : Pattern G}
theorem unbiased (hg : 8 ≤ g) (ha : a.1 ⊆ D) (Z : G → ℂ) :
    (∑ o : Obs G, (↑(dist D g Z o):ℂ)*decode a (read g o)) = decode a Z := by
  have e := factor D g Z (fun y i => symbol a y (val g i))
  simp only [letter_mean hg ha] at e
  exact e

theorem pair_bound (hg : 8 ≤ g) (u : ∀ y, ‖Z y‖=1) (ha : a.1 ⊆ D) (hb : b.1 ⊆ D) :
    ‖(∑ o : Obs G, (↑(dist D g Z o):ℂ)*(decode a (read g o)*conj (decode b (read g o))))
       - decode a Z*conj (decode b Z)‖ ≤ (1+g)^(b.1 ∩ a.1).card - 1 := by
  let U := fun y => symbol a y (Z y)*conj (symbol b y (Z y))
  have h := product_gap univ (coord D g Z a b) U
    (fun y => if y ∈ b.1 ∩ a.1 then 1+g else 1)
    (fun y => by simp [U,norm_mul,symbol_unit _ _ (u y)]) (coord_small hg u ha hb)
  rw [prod_ite_mem,univ_inter,prod_const] at h
  unfold decode read
  simp only [map_prod,← prod_mul_distrib]
  rw [factor D g Z (fun y i => symbol a y (val g i)*conj (symbol b y (val g i)))]
  exact h

end Observe
end
#print axioms Observe.dist_one
#print axioms Observe.env_total
#print axioms Observe.unbiased
#print axioms Observe.pair_bound

end Green27.Sparse

end

/- 67. Green27.ObserveVariance -/
section

namespace Green27.Sparse
open Finset

noncomputable section
namespace Observe
open scoped Classical ComplexConjugate
open Field
variable {I J : Type} [Fintype I] [Fintype J]

def avg (p : I → ℝ) (f : I → ℂ) := ∑ i, (p i:ℂ)*f i

theorem avg_const {p : I → ℝ} (h : ∑ i, p i = 1) (c : ℂ) :
    avg p (fun _ => c) = c := by
  rw [avg,← sum_mul,← Complex.ofReal_sum,h,Complex.ofReal_one,one_mul]
theorem avg_sub (p : I → ℝ) (f g : I → ℂ) :
    avg p (fun i => f i-g i) = avg p f - avg p g := by
  simp only [avg,mul_sub,sum_sub_distrib]
theorem avg_left (p : I → ℝ) (c : ℂ) (f : I → ℂ) :
    avg p (fun i => c*f i) = c*avg p f := by
  unfold avg; rw [mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)
theorem avg_right (p : I → ℝ) (c : ℂ) (f : I → ℂ) :
    avg p (fun i => f i*c) = avg p f*c := by
  simp only [avg,sum_mul,mul_assoc]
theorem avg_conj (p : I → ℝ) (f : I → ℂ) :
    avg p (fun i => conj (f i)) = conj (avg p f) := by
  simp only [avg,map_sum,map_mul,Complex.conj_ofReal]
theorem avg_swap (p : I → ℝ) (q : J → ℝ) (f : I → J → ℂ) :
    avg p (fun i => avg q (fun j => f i j)) = avg q (fun j => avg p (fun i => f i j)) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  exact sum_congr rfl (fun _ _ => by ring)

theorem avg_bound {p : I → ℝ} (h : ∀ i, 0 ≤ p i) {f : I → ℂ} {g : I → ℝ}
    (le : ∀ i, p i ≠ 0 → ‖f i‖ ≤ g i) : ‖avg p f‖ ≤ ∑ i, p i*g i := by
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h i)]
  by_cases z : p i=0
  · simp [z]
  exact mul_le_mul_of_nonneg_left (le i z) (h i)

theorem avg_uniform {p : I → ℝ} (pos : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1)
    {f : I → ℂ} {c : ℝ} (le : ∀ i, p i ≠ 0 → ‖f i‖ ≤ c) : ‖avg p f‖ ≤ c := by
  refine (avg_bound (g:=fun _ => c) pos le).trans ?_
  rw [← sum_mul,h,one_mul]

theorem cov_id {p : I → ℝ} (h : ∑ i, p i = 1) (f g : I → ℂ) :
    avg p (fun i => (f i-avg p f)*conj (g i-avg p g)) =
      avg p (fun i => f i*conj (g i)) - avg p f * conj (avg p g) := by
  simp only [map_sub,sub_mul,mul_sub,avg_sub]
  rw [avg_right,avg_left,avg_const h,avg_conj]
  ring

theorem diag_id (p : I → ℝ) (f : I → ℂ) :
    (∑ i, p i*‖f i‖^2) = (avg p (fun i => f i*conj (f i))).re := by
  simp only [avg,Complex.re_sum,Complex.re_ofReal_mul,Complex.mul_conj,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem quad_id (p : I → ℝ) (q : J → ℝ) (f : J → I → ℂ) :
    (∑ i, p i*‖avg q (fun a => f a i)‖^2) =
      (avg q (fun a => avg q (fun b => avg p (fun i => f a i*conj (f b i))))).re := by
  rw [diag_id p (fun i => avg q (fun a => f a i))]
  have e (i) : avg q (fun a => f a i) * conj (avg q (fun a => f a i)) =
      avg q (fun a => avg q (fun b => f a i*conj (f b i))) := by
    simp only [avg_left,avg_conj,avg_right]
  simp_rw [e]
  rw [avg_swap p q]
  simp_rw [avg_swap p q]

end Observe
end
#print axioms Observe.cov_id
#print axioms Observe.quad_id

noncomputable section
namespace Observe
open scoped Classical ComplexConjugate
open Field
variable {G : Type} [Fintype G] [DecidableEq G] {D : Finset G} {g v : ℝ}
    {q : Pattern G → ℝ} {Z : G → ℂ}

def estimate (q : Pattern G → ℝ) (Z : G → ℂ) := avg q (fun a => decode a Z)

theorem covariance (hg : 8 ≤ g) (u : ∀ y, ‖Z y‖=1)
    {a b : Pattern G} (ha : a.1 ⊆ D) (hb : b.1 ⊆ D) :
    ‖avg (dist D g Z) (fun o =>
      (decode a (read g o)-decode a Z)*conj (decode b (read g o)-decode b Z))‖ ≤
        (1+g)^(b.1 ∩ a.1).card - 1 := by
  have e := cov_id (dist_one D g Z) (fun o => decode a (read g o)) (fun o => decode b (read g o))
  unfold avg at *
  rw [unbiased hg ha,unbiased hg hb] at e
  rw [e]
  exact pair_bound hg u ha hb

theorem variance (hg : 8 ≤ g) (u : ∀ y, ‖Z y‖=1) (F : Family D g v q) :
    ∑ o, dist D g Z o*‖estimate q (read g o) - estimate q Z‖^2 ≤ v := by
  let f := fun a o => decode a (read g o)-decode a Z
  have e (o) : estimate q (read g o)-estimate q Z = avg q (fun a => f a o) :=
    (avg_sub _ _ _).symm
  simp_rw [e]
  rw [quad_id (dist D g Z) q f]
  refine (Complex.re_le_norm _).trans (avg_uniform F.pos F.one ?_)
  intro a ha
  refine le_trans ?_ (F.moment a ha)
  apply avg_bound F.pos
  intro b hb
  exact covariance hg u (F.sub a ha) (F.sub b hb)

theorem bias (F : Family D g v q) {z : ℂ}
    (e : ∀ a, q a ≠ 0 → ‖decode a Z - z‖ ≤ 1/256) :
    ‖estimate q Z - z‖ ≤ 1/256 := by
  have h := avg_uniform F.pos F.one (f:=fun a => decode a Z - z) e
  rwa [avg_sub,avg_const F.one] at h

def misses (q : Pattern G → ℝ) (g : ℝ) (z : ℂ) (o : Obs G) :=
  (1:ℝ)/16 < ‖estimate q (read g o)-z‖

theorem single_fail (hg : 8 ≤ g) (u : ∀ y, ‖Z y‖=1) (F : Family D g v q) {z : ℂ}
    (e : ∀ a, q a ≠ 0 → ‖decode a Z - z‖ ≤ 1/256) :
    (∑ o, if misses q g z o then dist D g Z o else 0) ≤ 1024*v := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (variance hg u F) (by norm_num : (0:ℝ) ≤ 1024))
  rw [mul_sum]
  apply sum_le_sum
  intro o _
  have p := (dist_le D hg u o).1
  split
  · rename_i bad
    unfold misses at bad
    have k := norm_sub_le (estimate q (read g o)-estimate q Z) (z-estimate q Z)
    rw [sub_sub_sub_cancel_right,norm_sub_rev z] at k
    have l : (1:ℝ)/32 ≤ ‖estimate q (read g o)-estimate q Z‖ := by linarith [bias F e]
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) l 2) p
    linarith only [h]
  positivity

end Observe
end
#print axioms Observe.variance
#print axioms Observe.bias
#print axioms Observe.single_fail

end Green27.Sparse

end

/- 68. Green27.CountRepeat -/
section

namespace Green27.Sparse
open Finset

noncomputable section
namespace Observe
open scoped Classical ComplexConjugate
open Field
variable {X R : Type} [Fintype X] [DecidableEq R]
def batch (k : ℕ) (P : X → ℝ) (o : Fin k → X) := ∏ i, P (o i)

theorem batch_sum (k : ℕ) (P : X → ℝ) :
    ∑ o, batch k P o = (∑ x, P x)^k := by
  unfold batch
  rw [← Fintype.prod_sum (κ:=fun _ : Fin k => X) (fun _ x => P x)]
  simp

theorem batch_pos (k : ℕ) {P : X → ℝ} (p : ∀ x, 0 ≤ P x) (o) :
    0 ≤ batch k P o := prod_nonneg fun _ _ => p _

def pen (b : ℝ) (M : X → Prop) (x : X) := if M x then b^2 else 1
def fits (S : Finset R) (b : ℝ) (M : R → X → Prop) {k} (o : Fin k → X) :=
  (∑ y ∈ S, batch k (pen b (M y)) o) < b^k

theorem pen_pos (b : ℝ) (M : X → Prop) (x : X) : 0 ≤ pen b M x := by
  unfold pen; split <;> positivity

theorem score_small {S : Finset R} {M : R → X → Prop} {b : ℝ} {k} {o : Fin k → X}
    (a : fits S b M o) {y} (hy : y ∈ S) : batch k (pen b (M y)) o < b^k := by
  apply lt_of_le_of_lt _ a
  exact single_le_sum (f:=fun i => batch k (pen b (M i)) o)
    (fun i _ => batch_pos k (pen_pos _ _) o) hy

theorem common {S : Finset R} {M N : R → X → Prop} {b : ℝ} {k} {o : Fin k → X}
    (big : 1 ≤ b) (a : fits S b M o) (c : fits S b N o)
    {y} (hy : y ∈ S) : ∃ i, ¬M y (o i) ∧ ¬N y (o i) := by
  by_contra! h
  have p : 0 < b := by linarith
  have l := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (score_small a hy).le
    (batch_pos k (pen_pos b (N y)) o)) (mul_lt_mul_of_pos_left (score_small c hy) (pow_pos p k))
  apply l.not_ge
  unfold batch
  rw [← prod_mul_distrib]
  have e : b^k*b^k = ∏ _ : Fin k, b^2 := by
    rw [prod_const,card_univ,Fintype.card_fin,sq,mul_pow]
  rw [e]
  apply prod_le_prod (fun _ _ => by positivity)
  intro i _
  have u := h i
  have z : 1 ≤ b^2 := one_le_pow₀ big
  unfold pen
  split_ifs <;> first | exact le_mul_of_one_le_right (sq_nonneg _) z | solve | simp | tauto

end Observe
end
#print axioms Observe.common

noncomputable section
namespace Observe
open scoped Classical ComplexConjugate
open Field
variable {X R : Type} [Fintype X] [DecidableEq R]

theorem pen_avg {b : ℝ} {P : X → ℝ} (p : ∀ x, 0 ≤ P x) (one : ∑ x, P x = 1)
    (M : X → Prop) (small : b^2*(∑ x, if M x then P x else 0) ≤ 1) :
    ∑ x, P x*pen b M x ≤ 2 := by
  calc
    _ ≤ ∑ x, (P x + b^2*(if M x then P x else 0)) := by
      apply sum_le_sum
      intro x _
      unfold pen
      split <;> linarith [p x]
    _ ≤ 2 := by rw [sum_add_distrib,← mul_sum,one]; linarith

theorem batch_pen {b : ℝ} {P : X → ℝ} (p : ∀ x, 0 ≤ P x) (k : ℕ) (M : X → Prop)
    (le : ∑ x, P x*pen b M x ≤ 2) :
    ∑ o, batch k P o*batch k (pen b M) o ≤ 2^k := by
  simp only [batch,← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin k => X) (fun _ x => P x*pen b M x),
    prod_const,card_univ,Fintype.card_fin]
  exact pow_le_pow_left₀ (sum_nonneg (fun _ _ => mul_nonneg (p _) (pen_pos _ _ _))) le k

theorem reliable {b : ℝ} {P : X → ℝ} (p : ∀ x, 0 ≤ P x) (one : ∑ x, P x = 1)
    (bp : 0 < b) (k : ℕ) (S : Finset R) (M : R → X → Prop)
    (small : ∀ y ∈ S, b^2*(∑ x, if M y x then P x else 0) ≤ 1)
    (room : 2*(S.card:ℝ)*2^k ≤ b^k) :
    (1:ℝ)/2 ≤ ∑ o, if fits S b M o then batch k P o else 0 := by
  let cost := fun o : Fin k → X => ∑ y ∈ S, batch k (pen b (M y)) o
  have total : ∑ o, batch k P o*cost o ≤ (S.card:ℝ)*2^k := by
    unfold cost
    simp only [mul_sum]
    rw [sum_comm]
    simpa only [nsmul_eq_mul] using (sum_le_card_nsmul S
      (fun y => ∑ o, batch k P o*batch k (pen b (M y)) o) ((2:ℝ)^k)
      (fun y hy => batch_pen p k _ (pen_avg p one _ (small y hy))))
  have a : ∑ o, (batch k P o - (if fits S b M o then batch k P o else 0))*b^k ≤
        ∑ o, batch k P o * cost o := by
    apply sum_le_sum
    intro o _
    split
    · rw [sub_self,zero_mul]
      exact mul_nonneg (batch_pos k p _) (sum_nonneg (fun _ _ => batch_pos _ (pen_pos _ _) _))
    rename_i h
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left (le_of_not_gt h) (batch_pos k p _)
  rw [← sum_mul,sum_sub_distrib,batch_sum,one,one_pow] at a
  apply le_of_mul_le_mul_right _ (pow_pos bp k)
  linarith only [a,total,room]

end Observe
end
#print axioms Observe.reliable

end Green27.Sparse

end

/- 69. Green27.CountModel -/
section

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
open Observe Field
def copies : ℕ := 40000000000
def cutoff (n : ℕ) := 2*stake n
def sufficient := 8/eta + amp 3

theorem gamma_large (s : Scale A.card) (more : sufficient ≤ (A.card:ℝ)^gap) :
    8 ≤ w.gamma := by
  have e : 8/eta ≤ (A.card:ℝ)^gap := (le_add_of_nonneg_right (amp_pos 3)).trans more
  have b := ((s.npow gap).times 2 s).up s (b:=1-2*beta) (by norm_num [gap,beta])
  have k : (A.card:ℝ)^gap ≤ Real.sqrt w.massN :=
    (Real.le_sqrt (Real.rpow_nonneg s.pos.le _) (Nat.cast_nonneg _)).mpr
      (b.2.trans (w.bounds s).1)
  unfold gamma
  rw [mul_comm]
  exact (div_le_iff₀ eta_pos).mp (e.trans k)

theorem score_gain {n : ℕ} (s : Scale n) (more : sufficient ≤ (n:ℝ)^gap) :
    cutoff n ^ 2 * (1024*varCap n) ≤ 1 := by
  have a : Cost n (amp 3) gap :=
    ⟨amp_pos _, (le_add_of_nonneg_left (div_nonneg (by norm_num) eta_pos.le)).trans more⟩
  have two := s.const (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have v := (two.prod a s).prod (s.npow smoothExp) s
  have e := ((two.prod (s.npow tExp) s).times 2 s).prod
    ((s.const (by norm_num : (0:ℝ) ≤ 1024) (by norm_num)).prod v s) s
  simpa only [Real.rpow_zero,cutoff,stake,varCap,slack] using
    (e.up s (b:=0) (by norm_num [gap,tExp,smoothExp])).2

theorem root_bound (s : Scale A.card) : w.roots.card ≤ A.card :=
  (card_filter_le _ _).trans (w.bounds s).2

theorem repeat_room (s : Scale A.card) (k : ℕ) (hk : k=copies) :
    2*(w.roots.card:ℝ)*2^k ≤ cutoff A.card ^ k := by
  have e : stake A.card^k = (A.card:ℝ)^2 := by
    unfold stake
    rw [← Real.rpow_mul_natCast s.pos.le]
    rw [show tExp*↑k=↑(2:ℕ) by rw [hk];norm_num [tExp,copies],Real.rpow_natCast]
  rw [cutoff,mul_pow,e,mul_comm ((2:ℝ)^k)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [sq]
  exact mul_le_mul (by exact_mod_cast s.big) (Nat.cast_le.mpr (w.root_bound s))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)

def failure (h x : ZMod p) := Observe.misses (w.prob x) w.gamma (chi h x)
def fitsAll {k} (h : ZMod p) (o : Fin k → Obs (ZMod p)) :=
  fits w.roots (cutoff A.card) (w.failure h) o

theorem cutoff_ok {n : ℕ} (s : Scale n) : 1 ≤ cutoff n := by
  unfold cutoff; linarith [stake_large s]

theorem recover (s : Scale A.card) (more : sufficient ≤ (A.card:ℝ)^gap)
    {h} (fine : w.fine h) (k : ℕ) (hk : k=copies) :
    (1:ℝ)/2 ≤ ∑ o, if w.fitsAll h o then batch k (dist w.T.D w.gamma (chi h)) o else 0 := by
  have g := w.gamma_large s more
  apply reliable (fun o => (dist_le w.T.D g (norm_chi h) o).1)
    (dist_one _ _ _) (zero_lt_one.trans_le (cutoff_ok s)) k _ _ _ (w.repeat_room s k hk)
  intro x hx
  have u := single_fail g (norm_chi h) (w.family s hx)
    (fun a ha => w.accuracy s hx ha fine)
  exact (mul_le_mul_of_nonneg_left u (sq_nonneg _)).trans (score_gain s more)

end Tab.Residual
end
#print axioms Tab.Residual.score_gain
#print axioms Tab.Residual.recover

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
open Observe Field

theorem agree (s : Scale A.card) {k : ℕ} {o : Fin k → Obs (ZMod p)}
    {h h' : ZMod p} (ne : h ≠ h') (a : w.fitsAll h o) (b : w.fitsAll h' o) :
    (turn (h-h') (sub_ne_zero.mpr ne)).Small w.roots (1/32) := by
  intro x hx
  obtain ⟨i,good,both⟩ := common (cutoff_ok s) a b hx
  apply close_phase ne
  have y := le_of_not_gt good
  have z := le_of_not_gt both
  let t := estimate (w.prob x) (read w.gamma (o i))
  have u : ‖t-chi h x‖ ≤ 1/16 := y
  have v : ‖t-chi h' x‖ ≤ 1/16 := z
  have e := norm_sub_le (t-chi h' x) (t-chi h x)
  rw [sub_sub_sub_cancel_left] at e
  linarith

theorem env_scale (k : ℕ) :
    (∑ o, batch k (envelope w.T.D w.gamma) o) ≤
       Real.exp ((16*k/eta)*Real.sqrt w.massN) := by
  rw [batch_sum,env_total]
  have g := w.gamma_pos
  have b := Real.add_one_le_exp (16/w.gamma)
  rw [add_comm] at b
  have p := pow_le_pow_left₀ (by positivity) b w.massN
  refine (pow_le_pow_left₀ (by positivity) p k).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul]
  congr 1
  have a := eta_pos
  have c : (0:ℝ) < w.massN := by exact_mod_cast w.size_pos
  have t := Real.sq_sqrt c.le
  unfold gamma
  field_simp
  nlinarith only [congrArg (fun y => y*(k:ℝ)) t]

end Tab.Residual
end
#print axioms Tab.Residual.agree
#print axioms Tab.Residual.env_scale

end Green27.Sparse

end

/- 70. Green27.CountPack -/
section

namespace Green27.Sparse
open Finset

noncomputable section
namespace Observe
open scoped Classical ComplexConjugate
open Field
theorem packing {X Y : Type} [Fintype Y] (S : Finset X) (P : X → Y → ℝ) (W : Y → ℝ)
    (hit : X → Y → Prop) [∀ x y, Decidable (hit x y)]
    (success : ∀ x ∈ S, (1:ℝ)/2 ≤ ∑ y, if hit x y then P x y else 0)
    (top : ∀ y, 0 ≤ W y) (bound : ∀ x y, P x y ≤ W y)
    (apart : ∀ x ∈ S, ∀ t ∈ S, x ≠ t → ∀ y, hit x y → hit t y → False) :
    (S.card:ℝ) ≤ 2 * ∑ y, W y := by
  have a := sum_le_sum (s:=S) success
  rw [sum_const,nsmul_eq_mul,sum_comm] at a
  have c : ∑ y, ∑ x ∈ S, (if hit x y then P x y else 0) ≤ ∑ y, W y := by
    apply sum_le_sum
    intro y _
    by_cases e : ∃ x ∈ S, hit x y
    · obtain ⟨x,hx,u⟩ := e
      rw [sum_eq_single_of_mem x hx,if_pos u]
      · exact bound _ _
      intro t ht ne
      exact if_neg (fun k => apart x hx t ht ne.symm y u k)
    push Not at e
    rw [sum_eq_zero (fun t ht => if_neg (e _ ht))]
    exact top y
  linarith only [a,c]

theorem count_fibers {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (B : ℝ)
    (cap : ∀ y, ((univ.filter (fun x => f x=y)).card:ℝ) ≤ B) :
    (Fintype.card X:ℝ) ≤ (Fintype.card Y:ℝ)*B := by
  have a := sum_le_card_nsmul univ (fun y => ∑ x : X with f x=y, (1:ℝ)) B
    (fun y _ => by simpa using cap y)
  rw [sum_fiberwise univ f] at a
  simpa using a

end Observe
end
#print axioms Observe.packing
#print axioms Observe.count_fibers

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
open Observe Field

def labelsCode (s : Scale A.card) (N : Finset (ZMod p)) (x : ZMod p) :=
  (bin w.M w.binN (by have := w.bins_ok s; omega) x,
   bin N (bins A.card) (by have := bins_pos s; omega) x)

def simultaneous (N : Finset (ZMod p)) :=
  ∃ t : Turn (ZMod p), t.Bounded ∧ t.Small w.M (1/(w.binN:ℝ)) ∧
    t.Small w.roots (1/32) ∧ t.Small N (1/(bins A.card:ℝ))

theorem base_fine (s : Scale A.card) {N x y} (e : w.labelsCode s N x=w.labelsCode s N y) :
    w.fine (x-y) := by
  by_cases ne : x=y
  · intro z _
    simp only [ne,sub_self,phase,zero_mul,ZMod.valMinAbs_zero,Int.cast_zero,zero_div,abs_zero]
    positivity
  exact Field.same (w.bins_ok s) ne (congrArg Prod.fst e)

theorem disjoint_fit (s : Scale A.card) {N x y a}
    (h : ¬w.simultaneous N) (ne : x ≠ y) (e : w.labelsCode s N x=w.labelsCode s N y)
    {k} (o : Fin k → Obs (ZMod p)) (u : w.fitsAll (x-a) o) (v : w.fitsAll (y-a) o) :
    False := by
  have g := w.agree s (sub_left_inj.not.mpr ne) u v
  apply h
  refine ⟨_,bounded (x-y) (sub_ne_zero.mpr ne),
    Field.same (w.bins_ok s) ne (congrArg Prod.fst e),?_,
    Field.same (bins_pos s) ne (congrArg Prod.snd e)⟩
  intro z hz
  have h' := g z hz
  change |phase (x-a-(y-a)) z| ≤ 1/32 at h'
  rw [sub_sub_sub_cancel_right] at h'
  exact h'

theorem box_cap (s : Scale A.card) (more : sufficient ≤ (A.card:ℝ)^gap)
    {N} (h : ¬w.simultaneous N) {B : Finset (ZMod p)}
    (same : ∀ x ∈ B, ∀ y ∈ B, w.labelsCode s N x=w.labelsCode s N y)
    (k : ℕ) (hk : k=copies) :
    (B.card:ℝ) ≤ 2*Real.exp ((16*k/eta)*Real.sqrt w.massN) := by
  rcases B.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · rw [card_empty,Nat.cast_zero]; positivity
  have g := w.gamma_large s more
  let E := envelope w.T.D w.gamma
  let P := fun x => dist w.T.D w.gamma (chi (x-a))
  let hit := fun x (o : Fin k → Obs (ZMod p)) => w.fitsAll (x-a) o
  have b (x) (o) : 0 ≤ P x o ∧ P x o ≤ E o := dist_le w.T.D g (norm_chi _) o
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (w.env_scale k) (by norm_num))
  apply packing B (fun x => batch k (P x)) (batch k E) hit
  · exact fun x hx => w.recover s more (w.base_fine s (same x hx a ha)) _ hk
  · exact batch_pos k (fun o => (b a o).1.trans (b a o).2)
  · exact fun x o => prod_le_prod (fun i _ => (b x (o i)).1) (fun i _ => (b x (o i)).2)
  exact fun x hx y hy ne o => w.disjoint_fit s h ne (same x hx y hy) o

end Tab.Residual
end
#print axioms Tab.Residual.disjoint_fit
#print axioms Tab.Residual.box_cap

end Green27.Sparse

end

/- 71. Green27.CountBox -/
section

namespace Green27.Sparse
open Finset

noncomputable section
namespace Tab.Residual
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (w : Residual A)
open Observe Field

theorem total_cap (s : Scale A.card) (more : sufficient ≤ (A.card:ℝ)^gap)
    {N} (h : ¬w.simultaneous N) (k : ℕ) (hk : k=copies) :
    (p:ℝ) ≤ ((w.binN:ℝ)^w.M.card * (bins A.card:ℝ)^N.card) *
      (2*Real.exp ((16*k/eta)*Real.sqrt w.massN)) := by
  have a := count_fibers (w.labelsCode s N)
    (2*Real.exp ((16*k/eta)*Real.sqrt w.massN)) (fun t => w.box_cap s more h
      (fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) k hk)
  simpa only [ZMod.card,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_coe,Nat.cast_mul,Nat.cast_pow] using a

def priceK : ℝ := 3+4*Real.log 128+16*copies/eta
theorem price_ge : 3+4*Real.log 128 ≤ priceK :=
  le_add_of_nonneg_right (div_nonneg (by positivity) eta_pos.le)
theorem price_pos : 0 < priceK :=
  lt_of_lt_of_le (by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 128)]) price_ge

theorem all_codes (s : Scale A.card) (more : sufficient ≤ (A.card:ℝ)^gap)
    (large : priceK*Real.sqrt A.card < Real.log p) {N} (small : N.card ≤ fee A.card) :
    w.simultaneous N := by
  by_contra no
  have ppos : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have bpos : 0 < w.binN := by have := w.bins_ok s;omega
  have dpos : 0 < bins A.card := by have := bins_pos s;omega
  have a := Real.log_le_log ppos (w.total_cap s more no copies rfl)
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_exp] at a
  have e : (w.M.card:ℝ)*Real.log w.binN+(N.card:ℝ)*Real.log (bins A.card) ≤
      2*Real.sqrt A.card := w.fee_bound s small
  have k : (16*(copies:ℝ))/eta*Real.sqrt w.massN ≤
      (16*(copies:ℝ))/eta*Real.sqrt A.card :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr (w.bounds s).2))
      (div_nonneg (by positivity) eta_pos.le)
  have l : Real.log 2 ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)).trans (by norm_num)
  have t : (1:ℝ) ≤ Real.sqrt A.card := by simpa using Real.sqrt_le_sqrt s.lt.le
  have g := mul_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 128)) (Real.sqrt_nonneg (A.card:ℝ))
  unfold priceK at large
  linarith only [large,a,e,k,l,t,g]

include w in
theorem contradiction (s : Scale A.card) (more : sufficient ≤ (A.card:ℝ)^gap)
    (nus : NoUniqueSums A) (large : priceK*Real.sqrt A.card < Real.log p) : False :=
  w.close s nus w.roots (w.few s) (fun _ hn => w.all_codes s more large hn)

end Tab.Residual
end
#print axioms Tab.Residual.all_codes
#print axioms Tab.Residual.contradiction

end Green27.Sparse

end

/- 72. Green27.CountClose -/
section

namespace Green27.Sparse
open Finset

open Tab.Residual Green27.Closure

/-- No choice of a growing parameter remains. The threshold is fixed
before choosing the prime or the set. -/
theorem largeSet : LargeSetEstimate := by
  obtain ⟨n₀,H⟩ := Scale.huge_for sufficient
  refine ⟨priceK,price_pos,n₀,?_⟩
  intro p hp _ A nus hn
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨s,more⟩ := H _ hn
  by_contra! large
  have old : (3+4*Real.log 128)*Real.sqrt A.card < Real.log p :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right price_ge (Real.sqrt_nonneg _)) large
  obtain ⟨w⟩ := Tab.residual s nus old
  exact w.contradiction s more nus large

theorem fixedLower : FixedLower := lower_iff_large.mpr largeSet

/-- The two-sided statement for the minimum cardinality over all NUS
sets in ZMod p, for every odd prime p. -/
theorem theorem11 : Theorem11 := theorem11_iff_lower.mpr fixedLower

/-- Fully expanded conclusion in terms of the original minimum. -/
theorem green27 :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p : ℕ, p.Prime → 2 < p →
      c * (Real.log p)^2 ≤ (Green27.Closure.m p : ℝ) ∧
      (Green27.Closure.m p : ℝ) ≤ C * (Real.log p)^2 :=
  theorem11

#print axioms largeSet
#print axioms fixedLower
#print axioms theorem11
#print axioms green27
#check green27

end Green27.Sparse

end

/- 73. Green27.FinalStatement -/
section

/-!
The two endpoints below expose the repair relation without any project
predicate. In particular both universal inputs may coincide. The second
formulation also supplies a witness for the upper bound at every prime.
-/

namespace Green27.Checked

theorem lower :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, p.Prime → 2 < p →
      ∀ A : Finset (ZMod p), 2 ≤ A.card →
        (∀ a ∈ A, ∀ b ∈ A, ∃ u ∈ A, ∃ v ∈ A,
           a+b = u+v ∧ ¬((a=u ∧ b=v) ∨ (a=v ∧ b=u))) →
        c*(Real.log p)^2 ≤ (A.card : ℝ) := by
  obtain ⟨c,hc,h⟩ := Sparse.fixedLower
  exact ⟨c,hc,fun p hp ho A ha repair => h p hp ho A ⟨ha,repair⟩⟩

theorem allPrimes :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p : ℕ, p.Prime → 2 < p →
      let Q : Finset (ZMod p) → Prop := fun A => 2 ≤ A.card ∧
        ∀ a ∈ A, ∀ b ∈ A, ∃ u ∈ A, ∃ v ∈ A,
          a+b = u+v ∧ ¬((a=u ∧ b=v) ∨ (a=v ∧ b=u))
      (∀ A, Q A → c*(Real.log p)^2 ≤ (A.card:ℝ)) ∧
      (∃ A, Q A ∧ (A.card:ℝ) ≤ C*(Real.log p)^2) := by
  obtain ⟨c,pc,l⟩ := Sparse.fixedLower
  obtain ⟨C,pC,u⟩ := Closure.upper_closed
  refine ⟨c,C,pc,pC,?_⟩
  intro p hp ho
  obtain ⟨A,nus,eq⟩ := Closure.attained hp ho
  exact ⟨l p hp ho,A,nus,by rw [eq]; exact u p hp ho⟩

theorem minimum :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p : ℕ, p.Prime → 2 < p →
      let m : ℕ := sInf {n : ℕ | ∃ A : Finset (ZMod p),
        (2 ≤ A.card ∧ ∀ a ∈ A, ∀ b ∈ A, ∃ u ∈ A, ∃ v ∈ A,
          a+b = u+v ∧ ¬((a=u ∧ b=v) ∨ (a=v ∧ b=u))) ∧ A.card = n}
      c*(Real.log p)^2 ≤ (m:ℝ) ∧ (m:ℝ) ≤ C*(Real.log p)^2 :=
  Sparse.green27

#check lower
#check allPrimes
#check minimum
#print axioms lower
#print axioms allPrimes
#print axioms minimum

end Green27.Checked

end

/- 74. Green27.RepairChannel -/
section

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

/-- The normalized data of the surviving trees. No hypothesis about a group
on V, or about the coefficient being constant across trees. -/
structure Ensemble (V I : Type) [Fintype I] where
  prob : I → ℝ
  pattern : I → Pattern V
  coeff : I → ℂ
  nonneg : ∀ i, 0 ≤ prob i
  total : ∑ i, prob i = 1
  unit : ∀ i, ‖coeff i‖ = 1

namespace Ensemble
variable (a : Ensemble V I)

def term (Z : V → ℂ) (i : I) := a.coeff i * decode (a.pattern i) Z
def evalAt (Z : V → ℂ) := avg a.prob (a.term Z)

def overlap (g v : ℝ) :=
  ∀ i, a.prob i ≠ 0 →
    ∑ j, a.prob j*((1+g)^((a.pattern j).1 ∩ (a.pattern i).1).card - 1) ≤ v

theorem variance {g v : ℝ} (hg : 8 ≤ g) (ov : a.overlap g v)
    {Z : V → ℂ} (u : ∀ y, ‖Z y‖=1) :
    ∑ o, dist univ g Z o*‖a.evalAt (read g o)-a.evalAt Z‖^2 ≤ v := by
  let f := fun i o => a.term (read g o) i - a.term Z i
  have e (o) : a.evalAt (read g o)-a.evalAt Z = avg a.prob (fun i => f i o) :=
    (avg_sub _ _ _).symm
  simp_rw [e]
  rw [quad_id (dist univ g Z) a.prob f]
  refine (Complex.re_le_norm _).trans (avg_uniform a.nonneg a.total ?_)
  intro i hi
  refine le_trans ?_ (ov i hi)
  apply avg_bound a.nonneg
  intro j _
  let z := fun i o => decode (a.pattern i) (read g o)-decode (a.pattern i) Z
  have eq : (fun o => f i o * conj (f j o)) =
     fun o => (a.coeff i * conj (a.coeff j)) * (z i o * conj (z j o)) := by
    funext o
    simp only [f,z,term,map_sub,map_mul]
    ring
  rw [eq,avg_left,norm_mul,norm_mul,Complex.norm_conj,a.unit,a.unit,one_mul,one_mul]
  exact covariance hg u (a:=(a.pattern i)) (b:=a.pattern j) (subset_univ _) (subset_univ _)

def miss (g eps : ℝ) (z : ℂ) (o : Obs V) := eps/4 < ‖a.evalAt (read g o) - z‖

theorem miss_bound {g v eps : ℝ} (hg : 8 ≤ g) (ov : a.overlap g v)
    {Z : V → ℂ} (u : ∀ y, ‖Z y‖=1) {z : ℂ}
    (bias : ‖a.evalAt Z - z‖ ≤ eps/8) (ep : 0 < eps) :
    (∑ o, if a.miss g eps z o then dist univ g Z o else 0) ≤ 64*v / eps^2 := by
  rw [le_div_iff₀ (by positivity),sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (a.variance hg ov u) (by norm_num : (0:ℝ)≤64))
  rw [mul_sum]
  apply sum_le_sum
  intro o _
  have p := (dist_le univ hg u o).1
  split
  · rename_i bad
    unfold miss at bad
    have k := norm_sub_le (a.evalAt (read g o)-a.evalAt Z) (z-a.evalAt Z)
    rw [sub_sub_sub_cancel_right,norm_sub_rev z] at k
    have l : eps/8 ≤ ‖a.evalAt (read g o)-a.evalAt Z‖ := by linarith
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) l 2) p
    linarith only [h]
  rw [zero_mul]
  positivity

end Ensemble

def UnitPhase (Z : V → ℂ) : Prop := ∀ i, ‖Z i‖ = 1
def Separated (D : Finset V) (eps : ℝ) (F : Finset (V → ℂ)) : Prop :=
  ∀ z ∈ F, ∀ z' ∈ F, z ≠ z' → ∃ i ∈ D, eps ≤ ‖z i - z' i‖

theorem finite_packing (D : Finset V) (F : Finset (V → ℂ))
    (a : V → Ensemble V I) {g v eps b : ℝ} (k : ℕ)
    (hg : 8 ≤ g) (ep : 0 < eps) (bp : 1 ≤ b)
    (small : b^2 * (64*v/eps^2) ≤ 1) (room : 2*(D.card:ℝ)*2^k ≤ b^k)
    (unit : ∀ z ∈ F, UnitPhase z)
    (ov : ∀ i ∈ D, (a i).overlap g v)
    (bias : ∀ z ∈ F, ∀ i ∈ D, ‖(a i).evalAt z - z i‖ ≤ eps/8)
    (sep : Separated D eps F) :
    (F.card:ℝ) ≤ 2*((1+16/g)^(Fintype.card V))^k := by
  let miss := fun z : V → ℂ => fun i => (a i).miss g eps (z i)
  let hit := fun z (o : Fin k → Obs V) => fits D b (miss z) o
  have p (z) (hz : z ∈ F) (o) := dist_le univ hg (unit z hz) o
  have e (o : Obs V) : 0 ≤ envelope univ g o :=
    (dist_le univ hg (Z:=fun _ : V => 1) (fun _ => norm_one) o).1.trans
      (dist_le univ hg (Z:=fun _ : V => 1) (fun _ => norm_one) o).2
  let P := fun z => fun o => if z ∈ F then batch k (dist univ g z) o else 0
  have bound : (F.card:ℝ) ≤ 2*∑ o, batch k (envelope (univ : Finset V) g) o := by
    apply packing F P _ hit
    · intro z hz
      simp only [P, if_pos hz]
      refine reliable (fun o => (p z hz o).1) (dist_one _ _ _)
        (zero_lt_one.trans_le bp) k D (miss z) ?_ room
      intro i hi
      exact (mul_le_mul_of_nonneg_left ((a i).miss_bound hg (ov i hi)
        (unit z hz) (bias z hz i hi) ep) (sq_nonneg b)).trans small
    · exact batch_pos _ e
    · intro z o
      unfold P
      split
      · rename_i hz
        exact prod_le_prod (fun i _ => (p z hz (o i)).1) (fun i _ => (p z hz (o i)).2)
      exact batch_pos _ e _
    intro z hz y hy ne o h l
    obtain ⟨i,hi,hfar⟩ := sep z hz y hy ne
    obtain ⟨j,hj,gj⟩ := common bp h l hi
    let t := (a i).evalAt (read g (o j))
    have u : ‖t-z i‖ ≤ eps/4 := le_of_not_gt hj
    have w : ‖t-y i‖ ≤ eps/4 := le_of_not_gt gj
    have d := norm_sub_le (t-y i) (t-z i)
    rw [sub_sub_sub_cancel_left] at d
    linarith
  rwa [batch_sum,env_total,card_univ] at bound

end
end Green27.Repair
#print axioms Green27.Repair.Ensemble.variance
#print axioms Green27.Repair.Ensemble.miss_bound
#print axioms Green27.Repair.finite_packing

end

/- 75. Green27.RepairScale -/
section

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
theorem thresholds (δ η C : ℝ) (hd : 0 < δ) (he : 0 < η) (hc : 0 ≤ C) :
    ∃ N k : ℕ, ∀ m : ℕ, N ≤ m →
      2 ≤ (m:ℝ) ∧ 8 ≤ η*Real.sqrt m ∧ 256*C ≤ (m:ℝ)^(δ/8) ∧
      2*(m:ℝ)*2^k ≤ (2*(m:ℝ)^(δ/16))^k := by
  obtain ⟨k,hk⟩ := exists_nat_gt (32/δ)
  obtain ⟨N,hN⟩ := exists_nat_gt (max 2 (max ((8/η)^2) ((256*C)^((δ/8)⁻¹))))
  refine ⟨N,k,?_⟩
  intro m hm
  have b := le_trans hN.le (Nat.cast_le.mpr hm)
  have h := (le_max_left _ _).trans b
  have g := (le_max_right _ _).trans b
  have one : 1 ≤ (m:ℝ) := by linarith
  refine ⟨h,?_,?_,?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ he).mp ((Real.le_sqrt (by positivity) (by positivity)).mpr
      ((le_max_left _ _).trans g))
  · have e := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans g)
      (show 0 ≤ δ/8 by positivity)
    rwa [Real.rpow_inv_rpow (by positivity) (by positivity)] at e
  · rw [mul_pow,mul_comm ((2:ℝ)^k),← Real.rpow_mul_natCast (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have z : 2 ≤ δ/16*k := by linarith [(div_lt_iff₀ hd).mp hk]
    have e := Real.rpow_le_rpow_of_exponent_le one z
    apply le_trans _ e
    rw [Real.rpow_two]
    nlinarith

theorem gain {m δ C eps : ℝ} (p : 0 < m) (hc : 0 ≤ C)
    (big : 256*C ≤ m^(δ/8)) (low : m^(-δ/8) ≤ eps) :
    (2*m^(δ/16))^2 * (64*(C*m^(-δ/2))/eps^2) ≤ 1 := by
  have ep : 0 < eps := lt_of_lt_of_le (Real.rpow_pos_of_pos p _) low
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  calc
    _ = 256*C * (m^(δ/16) * m^(δ/16) * m^(-δ/2)) := by ring
    _ ≤ m^(δ/8) * (m^(δ/16) * m^(δ/16) * m^(-δ/2)) :=
      mul_le_mul_of_nonneg_right big (by positivity)
    _ = (m^(-δ/8))^2 := by
      rw [sq, ← Real.rpow_add p, ← Real.rpow_add p, ← Real.rpow_add p, ← Real.rpow_add p]
      congr 1
      ring
    _ ≤ eps^2 := pow_le_pow_left₀ (Real.rpow_nonneg p.le _) low _

theorem envelope_bound {η : ℝ} (he : 0 < η) {m : ℕ} (hm : 2 ≤ (m:ℝ)) (k : ℕ) :
    2*((1+16/(η*Real.sqrt m))^m)^k ≤
      Real.exp ((1+16*k/η)*Real.sqrt m) := by
  have p : (0:ℝ)<m := by linarith
  have q : 1 ≤ Real.sqrt m := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ m by linarith)
  have u := Real.add_one_le_exp (16/(η*Real.sqrt m))
  rw [add_comm] at u
  have t := pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) u m) k
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul] at t
  have b : 2 ≤ Real.exp (Real.sqrt m) := by linarith [Real.add_one_le_exp (Real.sqrt m)]
  refine (mul_le_mul b t (by positivity) (by positivity)).trans (le_of_eq ?_)
  rw [← Real.exp_add,add_mul,one_mul]
  congr 2
  field_simp
  nlinarith only [congrArg (fun x => x*(k:ℝ)) (Real.sq_sqrt p.le)]

theorem extend_bound {X : Type} (F : Set X) {B : ℝ}
    (fin : ∀ S : Finset X, ↑S ⊆ F → (S.card:ℝ) ≤ B) :
    F.Finite ∧ (F.ncard:ℝ) ≤ B := by
  have h : F.Finite := by
    by_contra h
    obtain ⟨m,l⟩ := exists_nat_gt B
    obtain ⟨s,sub,e⟩ := Set.Infinite.exists_subset_card_eq h m
    have b := fin s sub
    rw [e] at b
    exact l.not_ge b
  refine ⟨h,?_⟩
  rw [Set.ncard_eq_toFinset_card F h]
  exact fin _ (by simp)

/-- An unconditional analytic implication. A separate combinatorial argument
must produce the ensembles and their overlap bound. -/
theorem packing_of_overlap {δ η C : ℝ} (hd : 0 < δ) (he : 0 < η) (hc : 0 ≤ C) :
    ∃ N : ℕ, ∃ A : ℝ, 0 < A ∧
    ∀ (V I : Type) [Fintype V] [DecidableEq V] [Fintype I],
      let m := Fintype.card V
      N ≤ m → ∀ (D : Finset V) (a : V → Ensemble V I) (eps : ℝ) (F : Set (V → ℂ)),
      (m:ℝ)^(-δ/8) ≤ eps →
      (∀ i ∈ D, (a i).overlap (η*Real.sqrt m) (C*(m:ℝ)^(-δ/2))) →
      (∀ z ∈ F, UnitPhase z) →
      (∀ z ∈ F, ∀ i ∈ D, ‖(a i).evalAt z - z i‖ ≤ eps/8) →
      (∀ z ∈ F, ∀ y ∈ F, z ≠ y → ∃ i ∈ D, eps ≤ ‖z i-y i‖) →
      F.Finite ∧ (F.ncard:ℝ) ≤ Real.exp (A*Real.sqrt m) := by
  obtain ⟨N,k,H⟩ := thresholds δ η C hd he hc
  refine ⟨N,1+16*k/η,by positivity,?_⟩
  intro V I _ _ _ m h D a eps F e ov unit bias sep
  obtain ⟨two,g,b,r⟩ := H m h
  have p : (0:ℝ) < m := by linarith
  have ep := lt_of_lt_of_le (Real.rpow_pos_of_pos p _) e
  have bp : 1 ≤ 2*(m:ℝ)^(δ/16) := by
    linarith [Real.one_le_rpow (show (1:ℝ) ≤ m by linarith) (show 0 ≤ δ/16 by positivity)]
  have room : 2*(D.card:ℝ)*2^k ≤ (2*(m:ℝ)^(δ/16))^k := by
    apply le_trans _ r
    have d : (D.card:ℝ) ≤ m := Nat.cast_le.mpr (card_le_univ _)
    gcongr
  apply extend_bound
  intro S hS
  exact (finite_packing D S a k g ep bp (gain p hc b e) room
    (fun z hz => unit z (hS hz)) ov (fun z hz => bias z (hS hz))
    (fun z hz y hy => sep z (hS hz) y (hS hy))).trans (envelope_bound he two k)

end
end Green27.Repair
#print axioms Green27.Repair.thresholds
#print axioms Green27.Repair.gain
#print axioms Green27.Repair.envelope_bound
#print axioms Green27.Repair.packing_of_overlap

end

/- 76. Green27.RepairSystem -/
section

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
open Tab
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- An edge index with zero weight at a start is absent there. Different
edge indices are allowed to have identical children. -/
structure System (V E : Type) [Fintype E] where
  y : V → E → V
  u : V → E → V
  v : V → E → V
  p : V → E → ℝ
  nonneg : ∀ x e, 0 ≤ p x e
  bound : ∀ x, ∑ e, p x e ≤ 1
  distinct : ∀ x e, p x e ≠ 0 →
    x ≠ y x e ∧ x ≠ u x e ∧ x ≠ v x e ∧ y x e ≠ u x e ∧ y x e ≠ v x e ∧ u x e ≠ v x e

inductive Tree (V E : Type) where
  | tip : V → Tree V E
  | node : V → E → Tree V E → Tree V E → Tree V E → Tree V E

inductive Shape where
  | tip
  | node : Shape → Shape → Shape → Shape

namespace Shape
def steps : Shape → ℕ
  | tip => 0
  | node a b c => 1+a.steps+b.steps+c.steps

def tail : ℕ → Shape
  | 0 => tip
  | n+1 => node (tail n) tip tip
def full (s : Shape) : ℕ → Shape
  | 0 => s
  | n+1 => node (full s n) (full s n) (full s n)
def plan (r l : ℕ) := full (tail l) r

theorem tail_steps (l) : (tail l).steps = l := by
  induction l with
  | zero => rfl
  | succ n ih => rw [tail,steps,ih,steps]; omega

theorem plan_steps (r l : ℕ) : (plan r l).steps = (3^r-1)/2 + 3^r*l := by
  have e : 2*(full (tail l) r).steps + 1 = 3^r * (2*l+1) := by
    induction r with
    | zero => rw [full,tail_steps,pow_zero,one_mul]
    | succ r ih =>
      rw [full,steps,pow_succ',mul_assoc,← ih]
      ring
  unfold plan
  rw [mul_add,mul_one,mul_left_comm (3^r) 2 l] at e
  have pos : 0 < (3:ℕ)^r := by positivity
  omega
end Shape

namespace System
variable (g : System V E)

def draw (x : V) : Law E where
  E f := ∑ e, g.p x e * f e
  add := by intro f h; simp only [mul_add,sum_add_distrib]
  scale := by intro c f; rw [mul_sum]; exact sum_congr rfl (fun _ _ => by ring)
  mono := fun h => sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h e) (g.nonneg _ _)
  one := by simpa using g.bound x

def M (f : V → ℝ) (x : V) :=
  (g.draw x).E (fun e => f (g.y x e)+f (g.u x e)+f (g.v x e))
def P (f : V → ℝ) (x : V) := (g.draw x).E fun e => f (g.y x e)
def loss (x : V) := 1-(g.draw x).mass
def sample : Shape → V → Law (Tree V E)
  | .tip, x => Law.single (.tip x)
  | .node a b c, x => (g.draw x).bind fun e =>
      (sample a (g.y x e)).bind fun s =>
      (sample b (g.u x e)).bind fun t =>
      (sample c (g.v x e)).bind fun w =>
        Law.single (.node x e s t w)

def policy (r l : ℕ) (x : V) := g.sample (Shape.plan r l) x
def roots (r l : ℕ) := univ.filter fun x => 3/4 ≤ (g.policy r l x).mass

theorem draw_eq (x : V) (f : E → ℝ) : (g.draw x).E f = ∑ e, g.p x e * f e := rfl
theorem loss_nonneg (x) : 0 ≤ g.loss x := sub_nonneg.mpr (g.draw x).one
theorem mono {f h : V → ℝ} (le : ∀ z, f z ≤ h z) (x : V) : g.M f x ≤ g.M h x :=
  (g.draw x).mono fun _ => add_le_add (add_le_add (le _) (le _)) (le _)
theorem M_pos {f : V → ℝ} (h : ∀ i, 0 ≤ f i) (x) : 0 ≤ g.M f x :=
  (g.draw x).pos fun _ => add_nonneg (add_nonneg (h _) (h _)) (h _)
theorem P_pos {f : V → ℝ} (h : ∀ i, 0 ≤ f i) (x) : 0 ≤ g.P f x :=
  (g.draw x).pos fun _ => h _
theorem le_M {f : V → ℝ} (h : ∀ i, 0 ≤ f i) (x) : g.P f x ≤ g.M f x :=
  (g.draw x).mono fun _ => (le_add_of_nonneg_right (h _)).trans (le_add_of_nonneg_right (h _))

theorem node_mean (a b c : Shape) (x : V) (f : Tree V E → ℝ) :
    (g.sample (.node a b c) x).E f =
      (g.draw x).E (fun e => (g.sample a (g.y x e)).E (fun s =>
        (g.sample b (g.u x e)).E (fun t =>
        (g.sample c (g.v x e)).E (fun w => f (.node x e s t w))))) := by
  rw [sample]; rfl
theorem node_mass (a b c : Shape) (x : V) :
    (g.sample (.node a b c) x).mass = (g.draw x).E (fun e =>
      (g.sample c (g.v x e)).mass * (g.sample b (g.u x e)).mass *
      (g.sample a (g.y x e)).mass) := by
  unfold Law.mass
  rw [node_mean]
  simp only [Law.const,one_mul]
end System

open Tab

namespace System
variable (g : System V E)
def Column (B : ℝ) : Prop :=
  ∀ f : V → ℝ, (∀ x, 0 ≤ f x) → ∑ x, g.M f x ≤ B*∑ x, f x

def gapAt (s : Shape) (x : V) := 1-(g.sample s x).mass
theorem gapAt_pos (s : Shape) (x : V) : 0 ≤ g.gapAt s x :=
  sub_nonneg.mpr (g.sample s x).one

theorem next_gap (a b c : Shape) (x) :
    g.gapAt (.node a b c) x ≤ g.loss x + (g.draw x).E (fun e =>
      g.gapAt a (g.y x e)+g.gapAt b (g.u x e)+g.gapAt c (g.v x e)) := by
  have mul_aux {p q : ℝ} (hp : p ≤ 1) (hq : q ≤ 1) : 1-p*q ≤ 1-p+(1-q) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq)]
  have aux {p q s : ℝ} (hp : p ≤ 1) (hq : q ≤ 1) (hs : s ≤ 1) (np : 0 ≤ p) :
      1-p*q*s ≤ 1-s+(1-q)+(1-p) := by
    have h : p*q ≤ 1 := (mul_le_of_le_one_right np hq).trans hp
    linarith only [mul_aux h hs,mul_aux hp hq]
  unfold gapAt loss
  rw [node_mass]
  rw [show (g.draw x).mass = (g.draw x).E (fun _ => 1) by rfl]
  have d := (g.draw x).mono (f:=fun e => 1-(g.sample c (g.v x e)).mass *
    (g.sample b (g.u x e)).mass * (g.sample a (g.y x e)).mass)
    (g:=fun e => 1-(g.sample a (g.y x e)).mass + (1-(g.sample b (g.u x e)).mass) +
      (1-(g.sample c (g.v x e)).mass)) (fun e =>
        aux (g.sample _ _).one (g.sample _ _).one (g.sample _ _).one (g.sample _ _).mass_pos)
  rw [Law.sub] at d
  linarith only [d]

theorem one_round {B : ℝ} (hb : 1 ≤ B) (col : g.Column B)
    {k : ℕ} {a b : Shape}
    (rec : ∑ i, g.gapAt b i ≤ (k:ℝ)*B^k * ∑ i, g.loss i)
    (le : ∀ x, g.gapAt a x ≤ g.loss x + g.M (g.gapAt b) x) :
    ∑ i, g.gapAt a i ≤ (↑(k+1:ℕ):ℝ)*B^(k+1) * ∑ i, g.loss i := by
  have bp : 0 ≤ B := by linarith
  refine (sum_le_sum (s:=univ) (fun i _ => le i)).trans ?_
  rw [sum_add_distrib,Nat.cast_add,Nat.cast_one,pow_succ]
  have t := col _ (g.gapAt_pos b)
  have u := mul_le_mul_of_nonneg_left rec bp
  have c := le_mul_of_one_le_left (sum_nonneg (s:=univ) (fun i _ => g.loss_nonneg i))
    (one_le_pow₀ hb (n:=k+1))
  rw [pow_succ] at c
  linarith only [t,u,c]

theorem total_gap {B : ℝ} (hb : 1 ≤ B) (col : g.Column B) (r l : ℕ) :
    ∑ i, g.gapAt (Shape.plan r l) i ≤ (↑(r+l:ℕ):ℝ)*B^(r+l)*∑ i, g.loss i := by
  have tail (n : ℕ) :
      ∑ i, g.gapAt (Shape.tail n) i ≤ (n:ℝ)*B^n*∑ i, g.loss i := by
    induction n with
    | zero => simp [gapAt,Shape.tail,sample,Law.mass,Law.single]
    | succ k ih =>
      rw [Shape.tail]
      apply g.one_round hb col ih
      intro x
      refine (g.next_gap _ _ _ x).trans (add_le_add le_rfl ?_)
      apply (g.draw x).mono
      intro e
      have t (y) : g.gapAt .tip y = 0 := by simp [gapAt,sample,Law.mass,Law.single]
      rw [t,t]
      exact add_le_add (add_le_add le_rfl (g.gapAt_pos _ _)) (g.gapAt_pos _ _)
  unfold Shape.plan
  induction r with
  | zero => rw [Shape.full,zero_add]; exact tail l
  | succ k ih =>
    rw [Shape.full,Nat.succ_add]
    exact g.one_round hb col ih (fun x => g.next_gap _ _ _ x)

theorem exceptional {B : ℝ} (hb : 1 ≤ B) (col : g.Column B) (r l : ℕ) :
    (((univ \ g.roots r l).card):ℝ) ≤ 4*↑(r+l:ℕ)*B^(r+l)*∑ i, g.loss i := by
  have a : ∑ _x ∈ univ \ g.roots r l, (1:ℝ) ≤
      ∑ x ∈ univ \ g.roots r l, 4*g.gapAt (Shape.plan r l) x := by
    apply sum_le_sum
    intro x hx
    have h : ¬3/4 ≤ (g.sample (Shape.plan r l) x).mass := fun u =>
      (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,u⟩)
    unfold gapAt
    linarith
  rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at a
  have c := sum_le_sum_of_subset_of_nonneg (subset_univ (univ \ g.roots r l))
    (f:=g.gapAt (Shape.plan r l)) (fun i _ _ => g.gapAt_pos _ _)
  exact a.trans ((mul_le_mul_of_nonneg_left (c.trans (g.total_gap hb col r l))
    (by norm_num : (0:ℝ) ≤ 4)).trans (le_of_eq (by ring)))
end System

namespace System
variable (g : System V E)

def matrix (x z : V) := g.M (fun y => if z=y then 1 else 0) x
theorem apply_matrix (f : V → ℝ) (x : V) : ∑ z, g.matrix x z * f z = g.M f x := by
  simp only [matrix, M,draw_eq,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp [add_mul,mul_add,mul_assoc,sum_add_distrib,mul_ite,ite_mul]

theorem by_columns {B : ℝ} (cap : ∀ z, ∑ x, g.matrix x z ≤ B) : g.Column B := by
  intro f hf
  simp_rw [← g.apply_matrix f]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (cap i) (hf _)

theorem all_roots {B : ℝ} (hb : 1 ≤ B) (cap : ∀ z, ∑ x, g.matrix x z ≤ B) (r l : ℕ)
    (no : ∀ x, g.loss x = 0) : g.roots r l = univ := by
  have e := g.exceptional hb (g.by_columns cap) r l
  simp only [no,sum_const_zero,mul_zero,Nat.cast_nonpos,nonpos_iff_eq_zero,card_eq_zero,
    sdiff_eq_empty_iff_subset] at e
  exact Subset.antisymm (subset_univ _) e
end System

end
end Green27.Repair
#print axioms Green27.Repair.Shape.plan_steps
#print axioms Green27.Repair.System.node_mass
#print axioms Green27.Repair.System.exceptional
#print axioms Green27.Repair.System.by_columns
#print axioms Green27.Repair.System.all_roots

end

/- 77. Green27.RepairSigned -/
section

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
open Tab
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

structure Signs (V E : Type) where
  y : V → E → Bool
  u : V → E → Bool
  v : V → E → Bool

structure Coeff (V E : Type) where
  z : V → E → ℂ
  unit : ∀ x j, ‖z x j‖ = 1

def sg (b : Bool) (z : ℂ) := if b then conj z else z
theorem sg_norm (b : Bool) (z) : ‖sg b z‖ = ‖z‖ := by cases b <;> simp [sg]
theorem sg_dist (b : Bool) (z w : ℂ) : ‖sg b z - sg b w‖ = ‖z-w‖ := by
  cases b <;> simp [sg,← map_sub]
theorem sg_mul (b : Bool) (z w : ℂ) : sg b (z*w) = sg b z * sg b w := by
  cases b <;> simp [sg]
theorem sg_sg (b c : Bool) (z) : sg b (sg c z) = sg (b ^^ c) z := by
  cases b <;> cases c <;> simp [sg]

namespace Tree
def sup : Tree V E → Finset V
  | .tip x => {x}
  | .node _ _ a b c => (a.sup ∪ b.sup) ∪ c.sup

def clean : Tree V E → Prop
  | .tip _ => True
  | .node _ _ a b c => a.clean ∧ b.clean ∧ c.clean ∧
    Disjoint a.sup b.sup ∧ Disjoint (a.sup ∪ b.sup) c.sup

variable (s : Signs V E) (w : Coeff V E)

def neg : Tree V E → Bool → Finset V
  | .tip x, t => if t then {x} else ∅
  | .node x e a b c, t =>
      (neg a (t ^^ s.y x e) ∪ neg b (t ^^ s.u x e)) ∪ neg c (t ^^ s.v x e)

theorem neg_sub (a : Tree V E) (t : Bool) : a.neg s t ⊆ a.sup := by
  induction a generalizing t with
  | tip x => cases t <;> simp [neg,sup]
  | node x j a b c ha hb hc =>
    rw [neg,sup]
    exact union_subset_union (union_subset_union (ha _) (hb _)) (hc _)

def response (Z : V → ℂ) : Tree V E → ℂ
  | .tip x => Z x
  | .node x e a b c =>
    w.z x e * sg (s.y x e) (response Z a) * sg (s.u x e) (response Z b) * sg (s.v x e) (response Z c)

theorem response_unit {Z : V → ℂ} (hz : UnitPhase Z) (t : Tree V E) :
    ‖t.response s w Z‖ = 1 := by
  induction t with
  | tip x => exact hz _
  | node x e a b c ha hb hc =>
    rw [response]
    simp only [norm_mul,sg_norm,w.unit,ha,hb,hc,one_mul]

theorem merge_decode (Z : V → ℂ) {S T L R : Finset V} (h : Disjoint S T)
    (hl : L ⊆ S) (hr : R ⊆ T) :
    decode (S ∪ T,L ∪ R) Z = decode (S,L) Z * decode (T,R) Z := by
  simp only [decode_restrict]
  rw [prod_union h]
  congr 1
  · apply prod_congr rfl
    intro i hi
    have n : i ∉ R := fun k => disjoint_left.mp h hi (hr k)
    simp [n]
  · apply prod_congr rfl
    intro i hi
    have n : i ∉ L := fun k => disjoint_left.mp h (hl k) hi
    simp [n]

theorem decompose (Z : V → ℂ) (a : Tree V E) (h : a.clean) (t : Bool) :
    sg t (a.response s w Z) =
      sg t (a.response s w (fun _ => 1)) * decode (a.sup, a.neg s t) Z := by
  induction a generalizing t with
  | tip x => cases t <;> simp [sup,neg,response,sg,decode_restrict,Observe.flip]
  | node x e a b c ha hb hc =>
    obtain ⟨h1,h2,h3,d1,d2⟩ := h
    rw [sup,neg,merge_decode _ d2 (union_subset_union (a.neg_sub s _) (b.neg_sub s _))
      (c.neg_sub s _),merge_decode _ d1 (a.neg_sub s _) (b.neg_sub s _)]
    rw [response,response]
    simp only [sg_mul,sg_sg]
    rw [ha h1,hb h2,hc h3]
    ring
end Tree

theorem product_error {a b c d : ℂ} (ha : ‖a‖=1) (hd : ‖d‖=1) :
    ‖a*b-c*d‖ ≤ ‖a-c‖ + ‖b-d‖ := by
  rw [show a*b-c*d = (a-c)*d + a*(b-d) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,ha,hd,one_mul,mul_one]

namespace System
variable (g : System V E) (s : Signs V E) (w : Coeff V E) (Z : V → ℂ)
def rhs (x : V) (e : E) :=
  w.z x e * sg (s.y x e) (Z (g.y x e)) * sg (s.u x e) (Z (g.u x e)) *
    sg (s.v x e) (Z (g.v x e))
def approximate (δ : ℝ) :=
  UnitPhase Z ∧ ∀ x, (g.draw x).E (fun j => ‖Z x-g.rhs s w Z x j‖) ≤ δ

theorem node_error (hz : UnitPhase Z) (x : V) (e : E) (a b c : Tree V E) :
    ‖Z x-(Tree.node x e a b c).response s w Z‖ ≤
    ‖Z x-g.rhs s w Z x e‖ +
    (‖Z (g.y x e)-a.response s w Z‖ + ‖Z (g.u x e)-b.response s w Z‖ +
      ‖Z (g.v x e)-c.response s w Z‖) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (g.rhs s w Z x e) _).trans (add_le_add le_rfl ?_)
  rw [Tree.response, rhs]
  refine (product_error ?_ ?_).trans ?_
  · simp [norm_mul,sg_norm,w.unit,hz _]
  · rw [sg_norm,Tree.response_unit _ _ hz]
  rw [sg_dist]
  apply add_le_add _ le_rfl
  refine (product_error ?_ ?_).trans ?_
  · simp [norm_mul,sg_norm,w.unit,hz _]
  · rw [sg_norm,Tree.response_unit _ _ hz]
  rw [sg_dist]
  apply add_le_add _ le_rfl
  rw [← mul_sub,norm_mul,w.unit,one_mul,sg_dist]
end System

theorem const_le {X : Type} (p : Law X) {u : ℝ} (hu : 0 ≤ u) :
    p.E (fun _ => u) ≤ u := (p.const u).le.trans (mul_le_of_le_one_right hu p.one)

theorem triple_E {X : Type} (p q r : Law X) (f g h : X → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (hh : ∀ i, 0 ≤ h i) {k : ℝ} (hk : 0 ≤ k) :
    p.E (fun a => q.E (fun b => r.E (fun c => k + (f a+g b+h c)))) ≤
    k+(p.E f+q.E g+r.E h) := by
  have e : ∀ (a b : X), r.E (fun c => k + (f a + g b + h c)) ≤
      k + (f a + g b + r.E h) := by
    intro a b
    rw [Law.add,Law.add]
    exact add_le_add (const_le r hk) (add_le_add (const_le r (add_nonneg (hf _) (hg _))) le_rfl)
  have y (a : X) : q.E (fun b => r.E (fun c => k + (f a + g b + h c))) ≤
      k + (f a + q.E g + r.E h) := by
    refine (q.mono (e a)).trans ?_
    rw [Law.add,Law.add,Law.add]
    have hp := r.pos (f:=h)
    exact add_le_add (const_le q hk)
      (add_le_add (add_le_add (const_le q (hf _)) le_rfl) (const_le q (hp hh)))
  refine (p.mono y).trans ?_
  rw [Law.add,Law.add,Law.add]
  exact add_le_add (const_le p hk)
    (add_le_add (add_le_add le_rfl (const_le p (q.pos hg))) (const_le p (r.pos hh)))

namespace System
variable (g : System V E) (s : Signs V E) (w : Coeff V E) (Z : V → ℂ)
theorem bias_raw {δ} (dp : 0 ≤ δ) (h : g.approximate s w Z δ)
    (a : Shape) (x : V) :
    (g.sample a x).E (fun t => ‖Z x-t.response s w Z‖) ≤ a.steps * δ := by
  induction a generalizing x with
  | tip => simp [sample,Law.single,Tree.response,Shape.steps]
  | node a b c ha hb hc =>
    rw [node_mean,Shape.steps]
    let k := fun j => ‖Z x-g.rhs s w Z x j‖
    let cost := fun i (t : Tree V E) => ‖Z i-t.response s w Z‖
    let upper := (a.steps:ℝ)*δ+b.steps*δ+c.steps*δ
    have e (j : E) :
        (g.sample a (g.y x j)).E (fun t => (g.sample b (g.u x j)).E (fun u =>
          (g.sample c (g.v x j)).E (fun v => cost x (.node x j t u v)))) ≤ k j + upper := by
      refine le_trans ((g.sample a _).mono (fun t => (g.sample b _).mono
        (fun u => (g.sample c _).mono (fun v => g.node_error s w Z h.1 x j t u v)))) ?_
      refine (triple_E _ _ _ (cost _) (cost _) (cost _) (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (norm_nonneg _)).trans ?_
      exact add_le_add le_rfl (add_le_add (add_le_add (ha _) (hb _)) (hc _))
    refine ((g.draw x).mono e).trans ?_
    rw [Law.add]
    refine (add_le_add (h.2 x) (const_le _ (show 0 ≤ upper by unfold upper; positivity))).trans ?_
    unfold upper
    push_cast
    exact le_of_eq (by ring)

theorem path_bias {δ} (dp : 0 ≤ δ) (h : g.approximate s w Z δ)
    (r l : ℕ) (x : V) :
    (g.policy r l x).E (fun t => ‖Z x-t.response s w Z‖) ≤
      (↑((3^r-1)/2 + 3^r*l : ℕ):ℝ)*δ := by
  rw [← Shape.plan_steps]
  exact g.bias_raw s w Z dp h _ _
end System

end
end Green27.Repair
#print axioms Green27.Repair.Tree.decompose
#print axioms Green27.Repair.System.node_error
#print axioms Green27.Repair.System.path_bias

end

/- 78. Green27.RepairFilter -/
section

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
open Tab
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
def allTrees (V E : Type) [Fintype V] [Fintype E] : Shape → Finset (Tree V E)
  | .tip => univ.image Tree.tip
  | .node a b c =>
      (univ : Finset V).biUnion fun x => (univ : Finset E).biUnion fun e =>
        (allTrees V E a).biUnion fun t => (allTrees V E b).biUnion fun u =>
          (allTrees V E c).image (Tree.node x e t u)

theorem System.support (g : System V E) (a : Shape) (x : V) :
    (g.sample a x).Ensures fun t => t ∈ allTrees V E a := by
  induction a generalizing x with
  | tip =>
    rw [sample]
    apply Law.single_aux
    exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
  | node a b c ha hb hc =>
    rw [sample]
    constructor
    intro f h H
    apply (g.draw x).mono
    intro e
    apply (ha _).le
    intro t ht
    apply (hb _).le
    intro u hu
    apply (hc _).le
    intro v hv
    apply H
    rw [allTrees]
    exact mem_biUnion.mpr ⟨x,mem_univ _,mem_biUnion.mpr ⟨e,mem_univ _,
      mem_biUnion.mpr ⟨t,ht,mem_biUnion.mpr ⟨u,hu,mem_image.mpr ⟨v,hv,rfl⟩⟩⟩⟩⟩

section
variable {X : Type} (p : Law X) (P : X → Prop)
def keep (f : X → ℝ) (t : X) : ℝ := if P t then f t else 0
def massOf := p.E (keep P fun _ => 1)
def atom (t : X) := p.E (fun x => if x=t then 1 else 0)
theorem atom_nonneg (t : X) : 0 ≤ atom p t := p.pos (fun _ => by split <;> norm_num)
theorem integral {S : Finset X} (h : p.Ensures (fun t => t ∈ S)) (f : X → ℝ) :
    (∑ i : S, atom p i * f i) = p.E f := by
  have k (i : X) : atom p i*f i = p.E (fun x => if x=i then f i else 0) := by
    unfold atom
    rw [mul_comm,← Law.scale]
    simp
  rw [← attach_eq_univ, sum_attach S (fun i => atom p i * f i)]
  simp_rw [k]
  rw [← p.sum]
  apply h.eq
  intro x hx
  exact sum_ite_eq_of_mem S x f hx
def probAt (t : X) := if P t then atom p t / massOf p P else 0
theorem normalize {S : Finset X} (h : p.Ensures (fun t => t ∈ S)) (f : X → ℝ) :
    (∑ i : S, probAt p P i * f i) = p.E (keep P f) / massOf p P := by
  rw [← integral p h,sum_div]
  apply sum_congr rfl
  intro i _
  simp only [probAt,keep]
  split <;> simp [div_mul_eq_mul_div]
theorem supported {t : X} (ht : probAt p P t ≠ 0) : P t := by
  by_contra n
  exact ht (if_neg n)
end

namespace System
variable (g : System V E)
abbrev GoodAt (a : Shape) (x : V) (Q : Tree V E → Prop) := massOf (g.sample a x) Q

/-- The law of all tree choices, conditioned on one predicate. -/
def conditional (a : Shape) (x : V) (Q : Tree V E → Prop)
    (s : Signs V E) (w : Coeff V E) (p : 0 < g.GoodAt a x Q) :
    Ensemble V ↥(allTrees V E a) where
  prob t := probAt (g.sample a x) Q t.val
  pattern t := (t.val.sup,t.val.neg s false)
  coeff t := t.val.response s w (fun _ => 1)
  nonneg t := by
    unfold probAt
    split
    · exact div_nonneg (atom_nonneg _ _) p.le
    exact le_rfl
  total := by
    have h := normalize (g.sample a x) Q (g.support a x) (fun _ => 1)
    simp only [mul_one] at h
    exact h.trans (div_self p.ne')
  unit t := t.val.response_unit s w (fun _ => norm_one)

theorem conditional_bias (a : Shape) (x : V) (Q : Tree V E → Prop)
    (s : Signs V E) (w : Coeff V E) {eps : ℝ}
    (p : 1/2 ≤ g.GoodAt a x Q) (clean : ∀ t, Q t → t.clean)
    (ep : 0 < eps) (k : 0 < a.steps) {Z}
    (h : g.approximate s w Z (eps/(16*a.steps))) :
    ‖(g.conditional a x Q s w (by linarith)).evalAt Z - Z x‖ ≤ eps/8 := by
  have pos : 0 < g.GoodAt a x Q := by linarith
  let A := g.conditional a x Q s w pos
  have eq : A.evalAt Z - Z x = avg A.prob (fun t => A.term Z t - Z x) := by
    rw [avg_sub,avg_const A.total]
    rfl
  change ‖A.evalAt Z-Z x‖ ≤ _
  rw [eq]
  let f := fun t : Tree V E => ‖Z x-t.response s w Z‖
  have le : ‖avg A.prob (fun t => A.term Z t - Z x)‖ ≤
      ∑ t : ↥(allTrees V E a), probAt (g.sample a x) Q t.val * f t.val := by
    apply avg_bound A.nonneg (g:=fun t => f t.val)
    intro t ht
    have m := supported (g.sample a x) Q (t:=t.val) ht
    have b := t.val.decompose s w Z (clean _ m) false
    simp only [sg,Bool.false_eq_true,ite_false] at b
    change ‖t.val.response s w (fun _ => 1)*decode (t.val.sup,t.val.neg s false) Z-Z x‖ ≤ _
    rw [← b,norm_sub_rev]
  refine le.trans ?_
  rw [normalize _ _ (g.support a x) f,div_le_iff₀ pos]
  have e : (g.sample a x).E (keep Q f) ≤ (g.sample a x).E f := by
    apply Law.mono
    intro t
    unfold keep
    split
    · exact le_rfl
    exact norm_nonneg _
  have b := e.trans (g.bias_raw s w Z (by positivity) h a x)
  have id : (a.steps:ℝ)*(eps/(16*a.steps))=eps/16 := by field_simp
  rw [id] at b
  change _ ≤ eps/8 * g.GoodAt a x Q
  linarith only [b,mul_le_mul_of_nonneg_left p ep.le]
end System

end
end Green27.Repair
#print axioms Green27.Repair.System.support
#print axioms Green27.Repair.normalize
#print axioms Green27.Repair.System.conditional_bias

end

/- 79. Green27.RepairGoal -/
section

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
open Tab
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

namespace System
variable (g : System V E)

/-- Nonnegative form of the edge weights. Each unordered edge is counted once
using the leaf order of its generating row. The integrands below are symmetric. -/
def graph (outgoing : Bool) (x : V) (f : V → V → ℝ) : ℝ :=
  if outgoing then (g.draw x).E (fun e => f (g.u x e) (g.v x e))
  else ∑ i, (g.draw i).E (fun e => if g.y i e = x then f (g.u i e) (g.v i e) else 0)

def pairTest (u v a b : V) : ℝ :=
  if (a=u ∧ b=v) ∨ (a=v ∧ b=u) then 1 else 0
def global (u v : V) := ∑ x, g.graph true x (pairTest u v)
def degree (b : Bool) (x u : V) :=
  g.graph b x (fun i j => if i=u ∨ j=u then 1 else 0)
def span (b : Bool) (x : V) (T : Finset V) :=
  g.graph b x (fun i j => if i ∈ T ∧ j ∈ T then 1 else 0)
def power (r : ℕ) (x y : V) := (g.M^[r]) (fun j => if y=j then 1 else 0) x

def nV (V : Type) [Fintype V] : ℝ := Fintype.card V

structure Spreading (B σ τ : ℝ) (r : ℕ) : Prop where
  cols : ∀ z, ∑ x, g.matrix x z ≤ B
  entry : ∀ x y, g.matrix x y ≤ B*nV V^(-1/2+τ)
  pairs : ∀ x y, g.global x y ≤ B*nV V^(-1/2+τ)
  degree : ∀ b x u, g.degree b x u ≤ B*nV V^(-1/2-σ)
  edge : ∀ b x u v, g.graph b x (pairTest u v) ≤ B/nV V
  spread : ∀ x y, g.power r x y ≤ B*nV V^(-1/2-σ)

def SparseLeaves (E₀ : ℝ) (T : Finset V) := ∀ b x, nV V*g.span b x T ≤ E₀
def good (E₀ : ℝ) (t : Tree V E) := t.clean ∧ g.SparseLeaves E₀ t.sup
def moment (E₀ γ : ℝ) (r l : ℕ) (x : V) (T : Finset V) :=
  (g.policy r l x).E (keep (g.good E₀) (fun t => (1+γ)^(t.sup ∩ T).card - 1)) /
    massOf (g.policy r l x) (g.good E₀)

def Enough (r l : ℕ) (E₀ : ℝ) :=
  ∀ x ∈ g.roots r l, 1/2 ≤ massOf (g.policy r l x) (g.good E₀)

def Overlaps (r l : ℕ) (E₀ γ v : ℝ) :=
  ∀ x ∈ g.roots r l, ∀ T : Finset V, T.card ≤ 3^r*(2*l+1) →
    g.SparseLeaves E₀ T → g.moment E₀ γ r l x T ≤ v

def lengthAt (rate m : ℝ) := ⌈rate*Real.log m⌉₊
def tests (r l : ℕ) := (3^r-1)/2 + 3^r*l
def Pack (r l : ℕ) (Δ C : ℝ) :=
  ∀ (eps : ℝ), (nV V)^(-Δ/8) ≤ eps → eps ≤ 1 →
  ∀ (s : Signs V E) (w : Coeff V E) (F : Set (V → ℂ)),
    (∀ z ∈ F, g.approximate s w z (eps/(16*(tests r l:ℝ)))) →
    (∀ z ∈ F, ∀ y ∈ F, z ≠ y → ∃ i ∈ g.roots r l, eps ≤ ‖z i-y i‖) →
    F.Finite ∧ (F.ncard:ℝ) ≤ Real.exp (C*Real.sqrt (nV V))

end System

structure Parameters where
  B : ℝ
  σ : ℝ
  τ : ℝ
  r : ℕ
  rate : ℝ
  hb : 3 ≤ B
  hr : 1 ≤ r
  ht : 0 ≤ τ
  gap : τ < σ
  hs : σ ≤ 1/2
  pos : 0 < rate
  growth : rate*Real.log (B+1) ≤ (σ-τ)/8

namespace Parameters
def Δ (a : Parameters) := a.σ-a.τ
def L (a : Parameters) (V : Type) [Fintype V] := System.lengthAt a.rate (System.nV V)
end Parameters

namespace Shape
def tips : Shape → ℕ
  | .tip => 1
  | .node a b c => a.tips+b.tips+c.tips

theorem tips_steps (a : Shape) : a.tips = 2*a.steps + 1 := by
  induction a with
  | tip => rfl
  | node a b c ha hb hc => rw [tips,steps,ha,hb,hc]; omega

theorem count (r l : ℕ) : (plan r l).tips = 3^r*(2*l+1) := by
  unfold plan
  induction r with
  | zero => rw [full,tips_steps,tail_steps,pow_zero,one_mul]
  | succ r ih =>
    rw [full,tips,ih,pow_succ']
    ring

theorem bound (a : Shape) {t : Tree V E} (ht : t ∈ allTrees V E a) :
    t.sup.card ≤ a.tips := by
  induction a generalizing t with
  | tip =>
    rw [allTrees] at ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    rw [tips,Tree.sup,card_singleton]
  | node a b c ha hb hc =>
    rw [allTrees] at ht
    obtain ⟨x,_,h⟩ := mem_biUnion.mp ht
    obtain ⟨e,_,h⟩ := mem_biUnion.mp h
    obtain ⟨t,hleft,h⟩ := mem_biUnion.mp h
    obtain ⟨u,hu,h⟩ := mem_biUnion.mp h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    rw [tips,Tree.sup]
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (ha hleft) (hb hu))) (hc hv))
end Shape

namespace System
variable (g : System V E)

theorem overlap_at {E₀ γ v : ℝ} {r l} (s : Signs V E) (w : Coeff V E)
    (mass : g.Enough r l E₀) (count : g.Overlaps r l E₀ γ v)
    {x} (hx : x ∈ g.roots r l) :
    (g.conditional (Shape.plan r l) x (g.good E₀) s w
      (lt_of_lt_of_le (by norm_num) (mass x hx))).overlap γ v := by
  intro t ht
  have h : g.good E₀ t.val := supported (g.policy r l x) (g.good E₀) (t:=t.val) ht
  let F := fun b : Tree V E => (1+γ)^(b.sup ∩ t.val.sup).card - 1
  change ∑ j : ↥(allTrees V E (Shape.plan r l)), probAt (g.policy r l x) (g.good E₀) j.val *
    F j.val ≤ _
  rw [policy,normalize _ _ (g.support (Shape.plan r l) x) F]
  apply count x hx t.val.sup _ h.2
  rw [← Shape.count]
  exact Shape.bound _ t.property

theorem tests_pos {r : ℕ} (hr : 1 ≤ r) (l : ℕ) : 0 < (Shape.plan r l).steps := by
  rw [Shape.plan_steps]
  have b : (3:ℕ)^1 ≤ 3^r := Nat.pow_le_pow_right (by norm_num) hr
  omega
end System

open System

/-- Recovery for arbitrary signed trees, without assuming pointwise control
of each row or each tree, from the two good-tree estimates of part (ii). -/
theorem from_good_trees {Δ η C : ℝ} (hp : 0 < Δ) (he : 0 < η) (hc : 0 ≤ C) :
    ∃ N : ℕ, ∃ A : ℝ, 0 < A ∧
      ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (g : System V E),
        N ≤ Fintype.card V → ∀ (r l : ℕ), 1 ≤ r → ∀ E₀ : ℝ, g.Enough r l E₀ →
        g.Overlaps r l E₀ (η*Real.sqrt (nV V)) (C*nV V^(-Δ/2)) →
        g.Pack r l Δ A := by
  obtain ⟨N,A,ap,h⟩ := packing_of_overlap hp he hc
  refine ⟨N+1,A,ap,?_⟩
  intro V E _ _ _ g large r l hr E₀ mass ov eps el _ s w F residual sep
  have np : 0 < nV V := by unfold nV; exact_mod_cast (show 0 < Fintype.card V by omega)
  have ep := (Real.rpow_pos_of_pos np _).trans_le el
  by_cases d : (g.roots r l).Nonempty
  · obtain ⟨x,hx⟩ := d
    let pick (i : V) := if i ∈ g.roots r l then i else x
    have ok (i) : pick i ∈ g.roots r l := by
      unfold pick
      split
      · assumption
      exact hx
    let data (i : V) := g.conditional (Shape.plan r l) (pick i) (g.good E₀) s w
      (lt_of_lt_of_le (by norm_num) (mass _ (ok i)))
    apply h V _ (by omega : N ≤ Fintype.card V) (g.roots r l) data eps F el _
      (fun z hz => (residual z hz).1) _ sep
    · intro i _
      exact g.overlap_at s w mass ov (ok i)
    intro z hz i hi
    have b := g.conditional_bias (Shape.plan r l) (pick i) (g.good E₀) s w
      (mass _ (ok i)) (fun _ ht => ht.1) ep (tests_pos hr l)
      (Z:=z) (by rw [Shape.plan_steps]; exact residual z hz)
    change ‖(data i).evalAt z - z (pick i)‖ ≤ eps/8 at b
    rw [show pick i=i from if_pos hi] at b
    exact b
  apply extend_bound
  intro S hS
  have c : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro z hz y hy
    by_contra ne
    obtain ⟨i,hi,_⟩ := sep z (hS hz) y (hS hy) ne
    exact d ⟨i,hi⟩
  exact le_trans (by exact_mod_cast c : (S.card:ℝ) ≤ 1)
    (Real.one_le_exp_iff.mpr (by positivity))

end
end Green27.Repair
#print axioms Green27.Repair.Shape.bound
#print axioms Green27.Repair.System.overlap_at
#print axioms Green27.Repair.from_good_trees

end

/- 80. Green27.RepairExcess -/
section

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
open Tab
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
def Tree.wt (f : V → ℝ) : Tree V E → ℝ
  | .tip x => f x
  | .node _ _ a b c => a.wt f * b.wt f * c.wt f

theorem Tree.wt_one {f : V → ℝ} (hf : ∀ x, 1 ≤ f x) (t : Tree V E) : 1 ≤ t.wt f := by
  induction t with
  | tip x => exact hf x
  | node x e a b c ha hb hc =>
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hb) hc

theorem Tree.wt_eq (f : V → ℝ) (t : Tree V E) (h : t.clean) :
    t.wt f = ∏ i ∈ t.sup, f i := by
  induction t with
  | tip x => simp [wt,sup]
  | node x e a b c ha hb hc =>
    obtain ⟨u,v,w,p,q⟩ := h
    rw [wt,sup,prod_union q,prod_union p,ha u,hb v,hc w]

theorem right_scale {X : Type} (p : Law X) (f : X → ℝ) (k : ℝ) :
    p.E (fun x => f x * k) = p.E f * k := by
  simp_rw [mul_comm _ k, Law.scale]

namespace System
variable (g : System V E)
def factors (T : Finset V) (γ : ℝ) (x : V) := if x ∈ T then 1+γ else 1
theorem factor_ge (T : Finset V) {γ : ℝ} (p : 0 ≤ γ) (x) : 1 ≤ factors T γ x := by
  unfold factors; split <;> linarith

def weighted (a : Shape) (f : V → ℝ) (x : V) :=
  (g.sample a x).E (Tree.wt f)
def excess (a : Shape) (f : V → ℝ) (x : V) :=
  g.weighted a f x - (g.sample a x).mass

theorem weight_node (a b c : Shape) (f : V → ℝ) (x) :
    g.weighted (.node a b c) f x =
    (g.draw x).E (fun e => g.weighted a f (g.y x e) *
      g.weighted b f (g.u x e) * g.weighted c f (g.v x e)) := by
  unfold weighted
  rw [node_mean]
  congr 1; funext e
  simp only [Tree.wt,Law.scale,right_scale]

theorem excess_eq (a : Shape) (f : V → ℝ) (x) :
    g.excess a f x = (g.sample a x).E (fun t => t.wt f - 1) := by
  rw [Law.sub];rfl

theorem excess_pos (a : Shape) {f : V → ℝ} (hf : ∀ i, 1 ≤ f i) (x) :
    0 ≤ g.excess a f x := by
  rw [g.excess_eq]
  exact Law.pos _ fun _ => sub_nonneg.mpr (Tree.wt_one hf _)

theorem pruning {r l : ℕ} {γ E₀ : ℝ} (p : 0 ≤ γ)
    (mass : g.Enough r l E₀) {x} (hx : x ∈ g.roots r l) (T : Finset V) :
    g.moment E₀ γ r l x T ≤ 2*g.excess (Shape.plan r l) (factors T γ) x := by
  let f := factors T γ
  have m := mass x hx
  have k : (g.policy r l x).E (keep (g.good E₀) fun t => (1+γ)^(t.sup ∩ T).card-1) ≤
      g.excess (Shape.plan r l) f x := by
    rw [g.excess_eq]
    apply Law.mono
    intro t
    unfold keep
    split
    · rename_i h
      rw [Tree.wt_eq _ _ h.1]
      unfold f factors
      rw [prod_ite_mem,prod_const]
    exact sub_nonneg.mpr (Tree.wt_one (factor_ge T p) _)
  unfold moment
  rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) m)]
  refine k.trans ?_
  have u := g.excess_pos (Shape.plan r l) (factor_ge T p) x
  linarith only [mul_le_mul_of_nonneg_left m u]
end System

open Tab
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace System
variable (g : System V E)
theorem triple_diff {a b c x y z K : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ax : a ≤ x) (by' : b ≤ y) (cz : c ≤ z)
    (hc : 0 ≤ c) (xk : x ≤ K) (yk : y ≤ K) (zk : z ≤ K) :
    x*y*z-c*b*a ≤ K^2*((x-a)+(y-b)+(z-c)) := by
  have k := ha.trans (ax.trans xk)
  have step {u v p : ℝ} (hu : u ≤ K) (hv : v ≤ K) (h : 0 ≤ v) (l : 0 ≤ p) :
      p*(u*v) ≤ K^2*p := by
    rw [sq,mul_comm p]; exact mul_le_mul_of_nonneg_right (mul_le_mul hu hv h k) l
  have e := step yk zk (hc.trans cz) (sub_nonneg.mpr ax)
  have d := step (ax.trans xk) zk (hc.trans cz) (sub_nonneg.mpr by')
  have f := step (ax.trans xk) (by'.trans yk) hb (sub_nonneg.mpr cz)
  linarith only [e,d,f]

theorem branch_bound {a : Shape} {f : V → ℝ} (hf : ∀ i, 1 ≤ f i) {U : ℝ}
    (cap : ∀ x, g.excess a f x ≤ U) (x : V) :
    g.excess (.node a a a) f x ≤ (U+1)^2 * g.M (g.excess a f) x := by
  have p (y) : (g.sample a y).mass ≤ g.weighted a f y :=
    sub_nonneg.mp (g.excess_pos a hf y)
  have l (y) : g.weighted a f y ≤ U+1 := by
    have k := cap y
    have h : (g.sample a y).mass ≤ 1 := (g.sample a y).one
    unfold excess at k; linarith
  unfold excess M
  rw [g.weight_node,g.node_mass,← Law.sub,← Law.scale]
  apply Law.mono
  intro e
  exact triple_diff (Law.mass_pos _) (Law.mass_pos _) (p _) (p _) (p _)
    (Law.mass_pos _) (l _) (l _) (l _)

theorem M_scale (f : V → ℝ) (k : ℝ) (x) :
    g.M (fun y => k*f y) x = k*g.M f x := by
  unfold M
  simp only [← mul_add,Law.scale]

theorem M_cap {f : V → ℝ} {U : ℝ} (p : 0 ≤ U) (k : ∀ i, f i ≤ U) (x) :
    g.M f x ≤ 3*U := by
  refine (g.mono (h:=fun _ => U) k x).trans ?_
  unfold M
  exact (const_le _ (by linarith : 0 ≤ U+U+U)).trans (le_of_eq (by ring))

def amp (U : ℝ) : ℕ → ℝ
  | 0 => 1
  | r+1 => (amp U r*(3^r*U)+1)^2*amp U r
theorem amp_nn (U : ℝ) (r) : 0 ≤ amp U r := by
  induction r with
  | zero => rw [amp]; norm_num
  | succ r ih => rw [amp]; positivity

theorem iterate_cap {f : V → ℝ} {U : ℝ} (p : 0 ≤ U) (k : ∀ i, f i ≤ U) (r x) :
    (g.M^[r]) f x ≤ 3^r*U := by
  induction r generalizing x with
  | zero => simpa using k x
  | succ r ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact g.M_cap (by positivity) ih x

theorem full_bound (a : Shape) {f : V → ℝ} (hf : ∀ i, 1 ≤ f i) {U : ℝ}
    (p : 0 ≤ U) (cap : ∀ x, g.excess a f x ≤ U) (r x) :
    g.excess (a.full r) f x ≤ amp U r * (g.M^[r]) (g.excess a f) x := by
  induction r generalizing x with
  | zero => rw [Shape.full,amp,one_mul];exact le_rfl
  | succ r ih =>
    rw [Shape.full,Function.iterate_succ_apply',amp]
    have b (y) := (ih y).trans (mul_le_mul_of_nonneg_left
      (g.iterate_cap p cap r y) (amp_nn _ _))
    apply (g.branch_bound hf b x).trans
    have v := g.mono ih x
    rw [g.M_scale] at v
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left v (sq_nonneg _)
end System

end
end Green27.Repair
#print axioms Green27.Repair.System.pruning
#print axioms Green27.Repair.System.full_bound

end

/- 81. Green27.RepairBlock -/
section

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
open Tab
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace System
variable (g : System V E)
def extra (f : V → ℝ) (i j : V) := f i*f j-1
def leak (f : V → ℝ) (x : V) :=
  (g.draw x).E fun e => extra f (g.u x e) (g.v x e)
def bump (f a : V → ℝ) (x : V) :=
  (g.draw x).E fun e => extra f (g.u x e) (g.v x e)*a (g.y x e)
def path (f : V → ℝ) (k : ℕ) := g.excess (Shape.tail k) f

theorem extra_nn {f : V → ℝ} (hf : ∀ x, 1 ≤ f x) (x y) :
    0 ≤ extra f x y := sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le (hf x) (hf y))
theorem path_pos {f : V → ℝ} (hf : ∀ i, 1 ≤ f i) (n x) :
    0 ≤ g.path f n x := g.excess_pos _ hf _

theorem path_next {f : V → ℝ} (hf : ∀ x, 1 ≤ f x) (k x) :
    g.path f (k+1) x ≤ g.P (g.path f k) x + g.bump f (g.path f k) x + g.leak f x := by
  have t (i) : g.weighted .tip f i = f i := by
    unfold weighted;rw [sample];rfl
  have m (i) : (g.sample .tip i).mass = 1 := by rw [sample];rfl
  unfold path excess
  rw [Shape.tail,g.node_mass,g.weight_node]
  unfold P bump leak
  rw [← Law.sub,← Law.add,← Law.add]
  apply Law.mono
  intro e
  simp only [t,m,one_mul]
  have pos := extra_nn hf (g.u x e) (g.v x e)
  have norm : (g.sample (Shape.tail k) (g.y x e)).mass ≤ 1 := (g.sample _ _).one
  have h := mul_le_mul_of_nonneg_left norm pos
  unfold extra at *
  linarith only [h]

theorem path_step {f : V → ℝ} (hf : ∀ x, 1 ≤ f x) {ρ : ℝ}
    (cap : ∀ i, g.leak f i ≤ ρ)
    {k : ℕ} {A : ℝ} (ap : 0 ≤ A) (b : ∀ y, g.path f k y ≤ A) (x) :
    g.path f (k+1) x ≤ g.M (g.path f k) x + ρ*(A+1) ∧
    g.path f (k+1) x + 1 ≤ (1+ρ)*(A+1) := by
  have r := g.path_next hf k x
  have u : g.bump f (g.path f k) x ≤ ρ*A := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (cap x) ap)
    unfold leak
    rw [← right_scale]
    apply Law.mono
    exact fun j => mul_le_mul_of_nonneg_left (b _) (extra_nn hf _ _)
  have d : g.P (g.path f k) x ≤ A :=
    ((g.draw x).mono (g:=fun _ => A) (fun _ => b _)).trans (const_le _ ap)
  exact ⟨by linarith [g.le_M (g.path_pos hf k) x,cap x],by linarith [cap x]⟩

theorem short_path {f : V → ℝ} (hf : ∀ x, 1 ≤ f x) {ρ : ℝ} (p : 0 ≤ ρ)
    (cap : ∀ i, g.leak f i ≤ ρ)
    {k : ℕ} {A : ℝ} (ap : 0 ≤ A) (b : ∀ y, g.path f k y ≤ A) (j x) :
    g.path f (k+j) x + 1 ≤ (1+ρ)^j*(A+1) := by
  induction j generalizing x with
  | zero => rw [pow_zero,one_mul,Nat.add_zero]; exact add_le_add_left (b x) 1
  | succ j ih =>
    rw [← Nat.add_assoc,pow_succ',mul_assoc]
    have d := g.path_pos hf (k+j) x
    have a := ih x
    have v := (g.path_step hf cap (A:=(1+ρ)^j*(A+1)-1)
      (by linarith) (fun y => by linarith [ih y]) x).2
    rwa [sub_add_cancel] at v
end System

open Tab
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace System
variable (g : System V E)
def penalty (ρ : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => 3*penalty ρ j + ρ*(1+ρ)^j

theorem penalty_pos {ρ : ℝ} (p : 0 ≤ ρ) (j : ℕ) : 0 ≤ penalty ρ j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [penalty];positivity

theorem block_step {f : V → ℝ} (hf : ∀ x, 1 ≤ f x) {ρ : ℝ} (p : 0 ≤ ρ)
    (cap : ∀ i, g.leak f i ≤ ρ)
    {k : ℕ} {A : ℝ} (ap : 0 ≤ A) (b : ∀ y, g.path f k y ≤ A) (j x) :
    g.path f (k+j) x ≤ (g.M^[j]) (g.path f k) x + penalty ρ j*(A+1) := by
  induction j generalizing x with
  | zero => simp [penalty]
  | succ j ih =>
    have d := g.path_pos hf (k+j) x
    have t (y) := g.short_path hf p cap ap b j y
    have v := (g.path_step hf cap (k:=k+j) (A:=(1+ρ)^j*(A+1)-1)
      (by linarith [t x]) (fun y => by linarith [t y]) x).1
    rw [sub_add_cancel] at v
    let u := (g.M^[j]) (g.path f k)
    let cost := penalty ρ j*(A+1)
    have h : g.M (g.path f (k+j)) x ≤ g.M u x + 3*cost := by
      apply (g.mono ih x).trans
      change g.M (fun y => u y+cost) x ≤ _
      have a : 0 ≤ cost := mul_nonneg (penalty_pos p _) (by positivity)
      have eq : g.M (fun y => u y+cost) x = g.M u x + (g.draw x).E (fun _ => 3*cost) := by
        unfold M
        rw [← Law.add]
        congr 1
        funext;ring
      rw [eq]
      exact add_le_add le_rfl (const_le _ (by positivity))
    rw [← Nat.add_assoc,Function.iterate_succ_apply',penalty]
    unfold u cost at h
    linarith only [v,h]

theorem blocks {f : V → ℝ} (hf : ∀ x, 1 ≤ f x) {ρ : ℝ} (p : 0 ≤ ρ)
    (cap : ∀ i, g.leak f i ≤ ρ) {r l : ℕ} {h : ℝ}
    (hp : 0 ≤ h) (tiny : penalty ρ r ≤ 1/2)
    (sp : ∀ k ≤ l, ∀ x, (g.M^[r]) (g.path f k) x ≤ h)
    {U : ℝ} (up : 0 ≤ U) (start : ∀ x, f x ≤ U)
    (t j : ℕ) (room : t+r*j ≤ l) (x) :
    g.path f (t+r*j) x ≤ (2*h+1)+(penalty ρ r)^j * ((1+ρ)^t*(U+1)) := by
  have pp := penalty_pos p r
  induction j generalizing x with
  | zero =>
    have a (y) : g.path f 0 y ≤ U := by
      simp only [path,excess,weighted,Shape.tail,sample,Law.single,Law.mass,Tree.wt]
      linarith [start y]
    have c := g.short_path hf p cap up a t x
    rw [zero_add] at c
    rw [Nat.mul_zero, Nat.add_zero, pow_zero]
    linarith
  | succ j ih =>
    rw [Nat.mul_succ,← Nat.add_assoc] at room ⊢
    have le : t+r*j ≤ l := by omega
    have e := g.block_step hf p cap (by positivity) (ih le) r x
    rw [pow_succ]
    linarith only [e,sp _ le x,
      mul_le_mul_of_nonneg_right tiny (show 0 ≤ 2*h+2 by positivity)]
end System

open Tab
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace System
variable (g : System V E)
theorem M_iter_pos {f : V → ℝ} (hf : ∀ i, 0 ≤ f i) (j x) : 0 ≤ (g.M^[j]) f x := by
  induction j generalizing x with
  | zero => exact hf _
  | succ j ih => rw [Function.iterate_succ_apply']; exact g.M_pos ih x

theorem power_apply (j : ℕ) (f : V → ℝ) (x) :
    ∑ y, g.power j x y * f y = (g.M^[j]) f x := by
  induction j generalizing x with
  | zero => simp [power]
  | succ j ih =>
    have a (y) : g.power (j+1) x y = ∑ z, g.matrix x z*g.power j z y := by
      unfold power
      rw [Function.iterate_succ_apply',g.apply_matrix]
    simp_rw [a,sum_mul,mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum,ih]
    rw [g.apply_matrix,Function.iterate_succ_apply']

theorem smooth {r : ℕ} {A d : ℝ} (p : 0 ≤ d)
    (bd : ∀ x y, g.power r x y ≤ d)
    {f : V → ℝ} (hf : ∀ i, 0 ≤ f i) (b : ∑ i, f i ≤ A) (x) :
    (g.M^[r]) f x ≤ d*A := by
  rw [← g.power_apply]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b p)
  rw [mul_sum]
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (bd x _) (hf y)

theorem path_total {f : V → ℝ} (hf : ∀ i, 1 ≤ f i)
    {B ρ T : ℝ} (bp : 1 ≤ B) (rp : 0 ≤ ρ) (tp : 0 ≤ T)
    (col : g.Column B)
    (cols : ∀ y, g.graph false y (extra f) ≤ ρ)
    (leak : ∑ x, g.leak f x ≤ T) (start : ∑ x, (f x-1) ≤ T)
    (k : ℕ) : ∑ x, g.path f k x ≤ ((k:ℝ)+1)*(B+ρ)^k*T := by
  have b : 0 ≤ B := by linarith
  induction k with
  | zero =>
    simpa [path,Shape.tail,weighted,excess,sample,Law.mass,Law.single,Tree.wt] using start
  | succ k ih =>
    let a := g.path f k
    have ap : ∀ x, 0 ≤ a x := g.path_pos hf k
    have bumpTotal : ∑ x, g.bump f a x ≤ ρ*∑ x, a x := by
      have e : ∑ x, g.bump f a x = ∑ y, g.graph false y (extra f)*a y := by
        unfold bump graph
        simp only [Bool.false_eq_true,ite_false,draw_eq,sum_mul]
        conv_rhs => rw [sum_comm]
        apply sum_congr rfl;intro i _
        conv_rhs => rw [sum_comm]
        apply sum_congr rfl;intro j _
        simp [mul_ite,ite_mul,mul_assoc]
      rw [e,mul_sum]
      exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (cols x) (ap x)
    have mp := (sum_le_sum (s:=univ) (fun x _ => g.le_M ap x)).trans (col a ap)
    have k1 := (sum_le_sum (s:=univ) (fun x _ => g.path_next hf k x))
    rw [sum_add_distrib,sum_add_distrib] at k1
    have u := mul_le_mul_of_nonneg_left ih (show 0 ≤ B+ρ by positivity)
    have v := le_mul_of_one_le_left tp (one_le_pow₀ (n:=k+1) (show 1 ≤ B+ρ by linarith))
    rw [Nat.cast_succ,pow_succ]
    rw [pow_succ] at v
    unfold a at mp bumpTotal
    linarith only [k1,mp,bumpTotal,u,v,leak]
end System

end
end Green27.Repair
#print axioms Green27.Repair.System.short_path
#print axioms Green27.Repair.System.block_step
#print axioms Green27.Repair.System.blocks
#print axioms Green27.Repair.System.power_apply
#print axioms Green27.Repair.System.path_total

end

/- 82. Green27.RepairEdges -/
section

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
open Tab
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace System
variable (g : System V E)
theorem graph_add (b x) (f h : V → V → ℝ) :
    g.graph b x (fun i j => f i j + h i j) = g.graph b x f + g.graph b x h := by
  cases b <;> simp [graph,draw_eq,← ite_add_ite,mul_add,sum_add_distrib,ite_add_zero]

theorem graph_scale (b x) (d : ℝ) (f : V → V → ℝ) :
    g.graph b x (fun i j => d * f i j) = d*g.graph b x f := by
  have aux (P : Prop) [Decidable P] (u : ℝ) :
      (if P then d*u else 0) = d*(if P then u else 0) := by split <;> simp
  cases b <;> simp only [graph,ite_false,ite_true,Bool.false_eq_true,aux,Law.scale,mul_sum]

theorem graph_mono {f h : V → V → ℝ} (l : ∀ i j, f i j ≤ h i j) (b x) :
    g.graph b x f ≤ g.graph b x h := by
  cases b
  · unfold graph
    simp only [Bool.false_eq_true,ite_false]
    apply sum_le_sum
    intro y _
    apply Law.mono
    intro e
    split
    · exact l _ _
    exact le_rfl
  exact (g.draw x).mono fun _ => l _ _

theorem graph_sum (b x) (T : Finset V) (f : V → V → V → ℝ) :
    g.graph b x (fun i j => ∑ u ∈ T, f u i j) = ∑ u ∈ T, g.graph b x (f u) := by
  induction T using Finset.induction_on with
  | empty => cases b <;> simp [graph,draw_eq]
  | @insert i T h ih => simp only [sum_insert h,graph_add,ih]

def hit (u i j : V) : ℝ := if i=u ∨ j=u then 1 else 0
def inside (T : Finset V) (i j : V) : ℝ := if i ∈ T ∧ j ∈ T then 1 else 0
theorem hit_nn (u i j : V) : 0 ≤ hit u i j := by unfold hit; split <;> norm_num
theorem pair_nn (a b i j : V) : 0 ≤ pairTest a b i j := by unfold pairTest;split <;> norm_num

theorem hit_total {B : ℝ} (col : ∀ z, ∑ x, g.matrix x z ≤ B) (a : V) :
    ∑ x, g.degree true x a ≤ B := by
  apply le_trans _ (col a)
  apply sum_le_sum
  intro x _
  apply (g.draw x).mono
  intro e
  by_cases h : g.u x e=a <;> by_cases k : g.v x e=a <;>
    simp [h,k,eq_comm] <;> split_ifs <;> norm_num

theorem span_total (T : Finset V) {c : ℝ} (pairs : ∀ i j, g.global i j ≤ c) :
    ∑ x, g.span true x T ≤ T.card*(T.card*c) := by
  have l (i j : V) : inside T i j ≤ ∑ a ∈ T, ∑ b ∈ T, pairTest a b i j := by
    unfold inside
    split
    · rename_i h
      refine le_trans ?_ (single_le_sum (f:=fun a => ∑ b ∈ T, pairTest a b i j)
        (fun _ _ => sum_nonneg fun _ _ => pair_nn _ _ _ _) h.1)
      exact (show 1 ≤ pairTest i j i j by simp [pairTest]).trans
        (single_le_sum (f:=fun b => pairTest i b i j) (fun _ _ => pair_nn _ _ _ _) h.2)
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => pair_nn _ _ _ _
  refine (sum_le_sum (s:=univ) (fun x _ => g.graph_mono l true x)).trans ?_
  simp_rw [g.graph_sum true _ T (fun a i j => ∑ b ∈ T, pairTest a b i j),
    g.graph_sum true _ T (fun b i j => pairTest _ b i j)]
  rw [sum_comm]
  have e (a : V) : ∑ x, ∑ b ∈ T, g.graph true x (pairTest a b) ≤ T.card*c := by
    rw [sum_comm]
    simpa only [nsmul_eq_mul,global] using sum_le_card_nsmul T (g.global a) c (fun b _ => pairs _ _)
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul T
    (fun a => ∑ x, ∑ b ∈ T, g.graph true x (pairTest a b)) _ (fun a _ => e a)
end System

open Tab
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace System
variable (g : System V E)
theorem edge_bound (T : Finset V) {γ : ℝ} (p : 0 ≤ γ) (b x) :
    g.graph b x (extra (factors T γ)) ≤
    2*γ*(∑ a ∈ T, g.degree b x a) + γ^2*g.span b x T := by
  have l (i j : V) : extra (factors T γ) i j ≤
      2*γ*(∑ u ∈ T, hit u i j) + γ^2 * inside T i j := by
    have u : 0 ≤ ∑ a ∈ T, hit a i j := sum_nonneg fun _ _ => hit_nn _ _ _
    have h : i ∈ T ∨ j ∈ T → 1 ≤ ∑ a ∈ T, hit a i j := by
      rintro (h|h)
      · exact (show 1 ≤ hit i i j by simp [hit]).trans
          (single_le_sum (f:=fun a => hit a i j) (fun _ _ => hit_nn _ _ _) h)
      exact (show 1 ≤ hit j i j by simp [hit]).trans
        (single_le_sum (f:=fun a => hit a i j) (fun _ _ => hit_nn _ _ _) h)
    by_cases t : i ∈ T
    · have k := h (Or.inl t)
      by_cases v : j ∈ T <;> simp [extra,factors,t,v,inside] <;> nlinarith
    by_cases v : j ∈ T
    · have k := h (Or.inr v)
      simp [extra,factors,t,v,inside]
      nlinarith
    simpa [extra,factors,t,v,inside] using mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) p) u
  refine (g.graph_mono l b x).trans ?_
  rw [g.graph_add,g.graph_scale,g.graph_scale,g.graph_sum b x T hit]
  exact le_rfl

theorem perturb {γ B σ τ : ℝ} {r : ℕ} (sp : g.Spreading B σ τ r)
    (p : 0 ≤ γ) {T : Finset V} {E₀} (hT : g.SparseLeaves E₀ T)
    (m : 0 < nV V) (b x) :
    g.graph b x (extra (factors T γ)) ≤
      2*γ*(T.card*(B*nV V^(-1/2-σ)))+γ^2*(E₀/nV V) := by
  apply (g.edge_bound T p b x).trans
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul T (g.degree b x) _ (fun i _ => sp.degree b x i)
  · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [le_div_iff₀ m,mul_comm]
    exact hT b x
end System

open Tab
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace System
variable (g : System V E)
theorem leak_sum {γ B σ τ : ℝ} {r : ℕ} (sp : g.Spreading B σ τ r)
    (p : 0 ≤ γ) (T : Finset V) :
    ∑ x, g.leak (factors T γ) x ≤
       2*γ*(T.card*B) + γ^2*(T.card*(T.card*(B*nV V^(-1/2+τ)))) := by
  have b : ∑ x, ∑ a ∈ T, g.degree true x a ≤ T.card*B := by
    rw [sum_comm]
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul T
      (fun a => ∑ x, g.degree true x a) B (fun a _ => g.hit_total sp.cols a)
  refine (sum_le_sum (s:=univ) (fun x _ => g.edge_bound T p true x)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left b (by positivity))
    (mul_le_mul_of_nonneg_left (g.span_total T sp.pairs) (sq_nonneg _))
end System

end
end Green27.Repair
#print axioms Green27.Repair.System.span_total
#print axioms Green27.Repair.System.perturb
#print axioms Green27.Repair.System.leak_sum

end

/- 83. Green27.RepairTargets -/
section

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
open System
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

def Coverage (a : Parameters) (E₀ : ℝ) (g : System V E) :=
  g.Enough a.r (a.L V) E₀

def ExpMoment (a : Parameters) (E₀ η C : ℝ) (g : System V E) :=
  g.Overlaps a.r (a.L V) E₀ (η*Real.sqrt (nV V)) (C*nV V^(-a.Δ/2))

def RootEstimate (a : Parameters) (g : System V E) :=
  let r := a.r
  let l := a.L V
  ((univ \ g.roots r l).card:ℝ) ≤ 4*↑(r+l:ℕ)*a.B^(r+l)*∑ i, g.loss i

theorem root_estimate (a : Parameters) (g : System V E) (h : g.Spreading a.B a.σ a.τ a.r) :
    RootEstimate a g :=
  g.exceptional (by linarith [a.hb]) (g.by_columns h.cols) _ _

/-- The good-tree requirement for the canonical roots in the proof of Theorem 2.2.
The constants are outside the quantifiers on the rows and both finite types. -/
def GoodTreeTarget : Prop :=
  ∀ a : Parameters, ∃ (N : ℕ) (E₀ η C : ℝ), 0 < E₀ ∧ 0 < η ∧ 0 < C ∧
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (g : System V E),
      N ≤ Fintype.card V → g.Spreading a.B a.σ a.τ a.r →
        Coverage a E₀ g ∧ ExpMoment a E₀ η C g

def RepairTreeTarget : Prop :=
  ∀ a : Parameters, ∃ (N : ℕ) (E₀ η C : ℝ), 0 < E₀ ∧ 0 < η ∧ 0 < C ∧
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (g : System V E),
      N ≤ Fintype.card V → g.Spreading a.B a.σ a.τ a.r →
        RootEstimate a g ∧ Coverage a E₀ g ∧ ExpMoment a E₀ η C g ∧
          g.Pack a.r (a.L V) a.Δ C

theorem repair_iff_good : RepairTreeTarget ↔ GoodTreeTarget := by
  constructor
  · intro h a
    obtain ⟨N,t,e,c,p,q,r,H⟩ := h a
    refine ⟨N,t,e,c,p,q,r,?_⟩
    intro V E _ _ _ g m h
    obtain ⟨_,b,d,_⟩ := H V E g m h
    exact ⟨b,d⟩
  intro h a
  obtain ⟨N,t,e,c,p,q,r,H⟩ := h a
  have hδ : 0 < a.Δ := sub_pos.mpr a.gap
  obtain ⟨N',A,ap,pack⟩ := from_good_trees hδ q r.le
  refine ⟨max N N',t,e,max c A,p,q,lt_of_lt_of_le r (le_max_left _ _),?_⟩
  intro V E _ _ _ g m sp
  obtain ⟨m1,m2⟩ := max_le_iff.mp m
  obtain ⟨b,d⟩ := H V E g m1 sp
  refine ⟨root_estimate a g sp,b,?_,?_⟩
  · intro x hx T ht ok
    exact (d x hx T ht ok).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  intro eps el eu s w F residual sep
  obtain ⟨fin,cap⟩ := pack V E g m2 a.r _ a.hr t b d eps el eu s w F residual sep
  exact ⟨fin,cap.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))⟩

/- Independent additive target. Ordered differences, restricted unordered
pairs, repeated summands in the iterated sumset, a single B before every h. -/
namespace Additive
variable {G : Type} [AddCommGroup G] [DecidableEq G]

def restricted (A : Finset G) := A.offDiag.image (fun z => z.1+z.2)
def repeated (A : Finset G) (x y : G) :=
  x ≠ y ∧ ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ x+y=u+v ∧
    ¬ ((x=u ∧ y=v) ∨ (x=v ∧ y=u))
def differences (A : Finset G) (R : ℕ) :=
  ∀ v : G, v ≠ 0 → (A.filter (fun x => x-v ∈ A)).card ≤ R

def growth (n R : ℕ) (C : ℝ) (B : Finset G) :=
  ∀ h : ℕ, 1 ≤ h →
    let S : Set G := {x | Word B h x}
    S.Finite ∧ Real.log (S.ncard:ℝ) ≤ C*Real.sqrt n + C*R*Real.log (2*h:ℝ)

def GrowthTarget : Prop :=
  ∀ δ σ K : ℝ, 0 < δ → δ < 1/2 → 0 < σ → σ ≤ 1/2 → 1 ≤ K →
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G) (R : ℕ),
      let n := A.card
      N ≤ n → differences A R → (R:ℝ) ≤ K*(n:ℝ)^(1/2-σ) →
      ((δ*(n:ℝ)^2 ≤ ((n.choose 2:ℕ):ℝ)-(restricted A).card →
        ∃ B ⊆ A, δ*n/4 ≤ (B.card:ℝ) ∧ growth n R C B) ∧
       ((∀ x ∈ A, δ*n ≤ ((A.filter (repeated A x)).card:ℝ)) → growth n R C A))
end Additive

end
end Green27.Repair
#print axioms Green27.Repair.root_estimate
#print axioms Green27.Repair.repair_iff_good

end

/- 84. Green27.RepairRoom -/
section

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
open System

structure Big (m u : ℝ) : Prop where
  two : 2 ≤ m
  step : 2 ≤ m^u
  small : 0 < u
  inv : 1/u ≤ m^u
def At (m x a : ℝ) := 0 ≤ x ∧ x ≤ m^a

variable {m u a b c x y z : ℝ}
theorem Big.one (s : Big m u) : 1 ≤ m := by linarith [s.two]
theorem Big.pos (s : Big m u) : 0 < m := by linarith [s.two]
theorem Big.const (s : Big m u) (hx : 0 ≤ x) (h : x ≤ 2) : At m x u :=
  ⟨hx,h.trans s.step⟩
theorem Big.power (s : Big m u) (a) : At m (m^a) a :=
  ⟨Real.rpow_nonneg s.pos.le _,le_rfl⟩
theorem At.up (p : At m x a) (s : Big m u) (h : a ≤ b) : At m x b :=
  ⟨p.1,p.2.trans (Real.rpow_le_rpow_of_exponent_le s.one h)⟩
theorem At.sub (p : At m x a) (l : 0 ≤ y) (h : y ≤ x) : At m y a := ⟨l,h.trans p.2⟩
theorem At.mul (p : At m x a) (q : At m y b) (s : Big m u) : At m (x*y) (a+b) := by
  refine ⟨mul_nonneg p.1 q.1,?_⟩
  rw [Real.rpow_add s.pos]
  exact mul_le_mul p.2 q.2 q.1 (Real.rpow_nonneg s.pos.le _)
theorem At.add (p : At m x a) (q : At m y b) (s : Big m u)
    (e₁ : a+u ≤ c) (e₂ : b+u ≤ c) : At m (x+y) c := by
  have two := s.const (x:=2) (by norm_num) le_rfl
  exact ⟨add_nonneg p.1 q.1,by
    linarith only [((p.mul two s).up s e₁).2, ((q.mul two s).up s e₂).2]⟩
theorem Big.log_size (s : Big m u) : At m (Real.log m) (2*u) := by
  have a := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos s.pos u)
  rw [Real.log_rpow s.pos] at a
  have b : At m (1/u) u := ⟨one_div_nonneg.mpr s.small.le,s.inv⟩
  refine ⟨Real.log_nonneg s.one,?_⟩
  rw [two_mul]
  refine le_trans ?_ (b.mul (s.power _) s).2
  rw [one_div,le_inv_mul_iff₀ s.small]
  linarith

theorem large_for {u : ℝ} (up : 0 < u) (D : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Big n u ∧ D ≤ (n:ℝ)^u := by
  let C := max (max (2:ℝ) (1/u)) D
  have pp : (0:ℝ) ≤ C := le_trans (by norm_num : (0:ℝ) ≤ 2)
    ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨M,h⟩ := exists_nat_gt (C^u⁻¹)
  refine ⟨M+2,?_⟩
  intro n hn
  have b := Real.rpow_le_rpow (Real.rpow_nonneg pp _)
    (h.le.trans (by exact_mod_cast (show M ≤ n by omega) : (M:ℝ) ≤ n)) up.le
  rw [Real.rpow_inv_rpow pp up.ne'] at b
  obtain ⟨t,e⟩ := max_le_iff.mp b
  exact ⟨⟨by exact_mod_cast (show 2 ≤ n by omega),(max_le_iff.mp t).1,up,
    (max_le_iff.mp t).2⟩,e⟩
namespace Parameters
variable (p : Parameters)
def inc := p.Δ/256
theorem dp : 0 < p.Δ := sub_pos.mpr p.gap
theorem ip : 0 < p.inc := div_pos p.dp (by norm_num)
theorem bp : 1 ≤ p.B := by linarith [p.hb]
theorem ds : p.Δ ≤ p.σ := sub_le_self _ p.ht
def ready (m : ℝ) :=
  Big m p.inc ∧ p.B+1 ≤ m^p.inc ∧ p.rate ≤ m^p.inc ∧ (3:ℝ)^p.r ≤ m^p.inc

theorem threshold : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → p.ready n := by
  obtain ⟨N,h⟩ := large_for p.ip (max (p.B+1) (max p.rate ((3:ℝ)^p.r)))
  refine ⟨N,fun n hn => ?_⟩
  simpa only [ready,max_le_iff] using h n hn

theorem lengths {m : ℝ} (h : p.ready m) :
    At m (lengthAt p.rate m + (1:ℝ)) (4*p.inc) ∧
    At m ((3:ℝ)^p.r * (2*lengthAt p.rate m + 1)) (7*p.inc) := by
  have s := h.1
  have v : At m p.rate p.inc := ⟨p.pos.le,h.2.2.1⟩
  have a : (lengthAt p.rate m:ℝ) < p.rate*Real.log m+1 :=
    Nat.ceil_lt_add_one (mul_nonneg p.pos.le (Real.log_nonneg s.one))
  have t := v.mul s.log_size s
  have u := s.const (x:=2) (by norm_num) le_rfl
  have k := (t.add u s (c:=4*p.inc) (by linarith) (by linarith [p.ip])).sub
    (show (0:ℝ) ≤ lengthAt p.rate m+1 by positivity) (by linarith)
  have r : At m ((3:ℝ)^p.r) p.inc := ⟨by positivity,h.2.2.2⟩
  refine ⟨k,((r.mul (u.mul k s) s).up s (b:=7*p.inc) (by linarith [p.ip])).sub (by positivity) ?_⟩
  gcongr
  linarith
end Parameters

namespace Parameters
variable (p : Parameters)
theorem base_pow (h : p.ready m) {ρ : ℝ} (hr : 0 ≤ ρ) (r1 : ρ ≤ 1) {k : ℕ}
    (le : k ≤ lengthAt p.rate m) : At m ((p.B+ρ)^k) (p.inc+p.Δ/8) := by
  have s := h.1
  have bp := p.bp
  have b : At m (p.B+1) p.inc := ⟨by linarith,h.2.1⟩
  have l : (k:ℝ) ≤ p.rate*Real.log m+1 :=
    (Nat.cast_le.mpr le).trans (Nat.ceil_lt_add_one
      (mul_nonneg p.pos.le (Real.log_nonneg s.one))).le
  refine (b.mul (s.power (p.Δ/8)) s).sub (pow_nonneg (by linarith) k) ?_
  refine (pow_le_pow_left₀ (by linarith) (show p.B+ρ ≤ p.B+1 by linarith) k).trans ?_
  apply (Real.log_le_log_iff (by positivity) (mul_pos (by linarith)
    (Real.rpow_pos_of_pos s.pos _))).mp
  rw [Real.log_pow,Real.log_mul (by linarith) (Real.rpow_pos_of_pos s.pos _).ne',
    Real.log_rpow s.pos]
  unfold Δ
  linarith only [mul_le_mul_of_nonneg_right l (Real.log_nonneg (show 1 ≤ p.B+1 by linarith)),
    mul_le_mul_of_nonneg_right p.growth (Real.log_nonneg s.one)]

theorem root_cost (h : p.ready m) : At m (Real.sqrt m) (1/2) :=
  ⟨Real.sqrt_nonneg _,(Real.sqrt_eq_rpow m).le⟩

theorem big_leak (h : p.ready m) (t : At m x (7*p.inc)) (g : At m y (1/2)) :
    At m (2*y*(x*p.B) + y^2*(x*(x*(p.B*m^(-1/2+p.τ))))) (1/2+p.τ+16*p.inc) := by
  have s := h.1
  have b : At m p.B p.inc := ⟨by linarith [p.bp],by linarith [h.2.1]⟩
  have a := ((s.const (x:=2) (by norm_num) le_rfl).mul g s).mul (t.mul b s) s
  have c := (g.mul g s).mul (t.mul (t.mul (b.mul (s.power (-1/2+p.τ)) s) s) s) s
  rw [sq]
  exact a.add c s (by linarith [p.ip,p.ht]) (by linarith)

theorem final_smooth (h : p.ready m) {k : ℕ} (le : k ≤ lengthAt p.rate m)
    {ρ : ℝ} (hr : 0 ≤ ρ) (r1 : ρ ≤ 1) (mass : At m x (1/2+p.τ+16*p.inc)) :
    p.B*m^(-1/2-p.σ)*(((k:ℝ)+1)*(p.B+ρ)^k*x) ≤ m^(-p.Δ/2) := by
  have s := h.1
  have b : At m p.B p.inc := ⟨by linarith [p.bp],by linarith [h.2.1]⟩
  have t := (p.lengths h).1.sub (show (0:ℝ) ≤ k+1 by positivity)
    (add_le_add_left (Nat.cast_le.mpr le) _)
  exact (((b.mul (s.power (-1/2-p.σ)) s).mul
    ((t.mul (p.base_pow h hr r1 le) s).mul mass s) s).up s (b:=-p.Δ/2)
    (by unfold inc Δ; linarith [p.gap])).2

def rho := Real.exp (-(p.r:ℝ)/p.rate) / (2 * (4:ℝ)^p.r)
theorem rho_pos : 0 < p.rho := by unfold rho; positivity
theorem rho_bound : p.rho ≤ 1/2 := by
  have b : Real.exp (-(p.r:ℝ)/p.rate) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by simp) p.pos.le)
  unfold rho
  rw [div_le_iff₀ (by positivity)]
  linarith [one_le_pow₀ (by norm_num : (1:ℝ)≤4) (n:=p.r)]

def eta (E₀ : ℝ) := p.rho/(2*(E₀+1))
theorem eta_ok {E₀ : ℝ} (pos : 0 < E₀) :
    0 < p.eta E₀ ∧ p.eta E₀ ≤ 1 ∧ p.eta E₀*2*(E₀+1)=p.rho := by
  unfold eta
  have a := p.rho_pos
  refine ⟨by positivity,?_,by field_simp⟩
  rw [div_le_iff₀ (by positivity)]
  linarith [p.rho_bound]
end Parameters

namespace Parameters
variable (p : Parameters)

theorem local_leak (h : p.ready m) {E₀ : ℝ} (hp : 0 < E₀)
    (t : At m x (7*p.inc)) :
    2*(p.eta E₀*Real.sqrt m)*(x*(p.B*m^(-1/2-p.σ)))+
      (p.eta E₀*Real.sqrt m)^2*(E₀/m) ≤ p.rho := by
  have s := h.1
  have b : At m p.B p.inc := ⟨by linarith [p.bp],by linarith [h.2.1]⟩
  have a := ((s.const (x:=2) (by norm_num) le_rfl).mul (p.root_cost h) s).mul
    (t.mul (b.mul (s.power (-1/2-p.σ)) s) s) s
  have e := (a.up s (b:=0) (by unfold inc Δ; linarith [p.ht,p.gap])).2
  rw [Real.rpow_zero] at e
  obtain ⟨ep,eb,eq⟩ := p.eta_ok hp
  rw [mul_pow,Real.sq_sqrt s.pos.le,show (p.eta E₀)^2*m*(E₀/m)=(p.eta E₀)^2*E₀ by
    have := s.pos; field_simp]
  have z := mul_le_mul_of_nonneg_left e ep.le
  have k := mul_le_mul_of_nonneg_right (show p.eta E₀^2 ≤ p.eta E₀ by nlinarith) hp.le
  linarith only [eq,k,z,p.rho_pos]

theorem penalty_small (j : ℕ) : penalty p.rho j ≤ 4^j*p.rho := by
  have a := p.rho_pos
  induction j with
  | zero => rw [penalty,pow_zero];linarith
  | succ j ih =>
    have e := pow_le_pow_left₀ (by positivity) (show 1+p.rho ≤ 4 by linarith [p.rho_bound]) j
    rw [penalty,pow_succ]
    linarith only [ih,mul_le_mul_of_nonneg_left e a.le]

theorem decay : penalty p.rho p.r ≤ 1/2 ∧
    penalty p.rho p.r ≤ Real.exp (-(p.r:ℝ)/p.rate) := by
  have e := p.penalty_small p.r
  have v : 4^p.r*p.rho = Real.exp (-(p.r:ℝ)/p.rate)/2 := by
    unfold rho
    field_simp
  rw [v] at e
  have b : Real.exp (-(p.r:ℝ)/p.rate) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by simp) p.pos.le)
  constructor <;> linarith [Real.exp_pos (-(p.r:ℝ)/p.rate)]

def U := 3 + Real.exp ((p.r:ℝ)/p.rate) * 2^p.r * 3
theorem U_pos : 0 < p.U := by unfold U;positivity

theorem vanish (hm : 1 ≤ m) (l : ℕ) (hl : p.rate*Real.log m ≤ l)
    {γ : ℝ} (gp : 0 ≤ γ) (ge : γ ≤ Real.sqrt m) :
    2*m^(-p.Δ/2)+1 + penalty p.rho p.r^(l/p.r)*((1+p.rho)^(l%p.r)*(1+γ+1)) ≤ p.U := by
  let j := l/p.r
  have h := Nat.mod_add_div l p.r
  have pp := p.pos
  have k : (↑(l%p.r):ℝ) < p.r := Nat.cast_lt.mpr (Nat.mod_lt _ p.hr)
  have e : (↑(l%p.r):ℝ)+(p.r:ℝ)*j=l := by exact_mod_cast h
  have mpos := zero_lt_one.trans_le hm
  have bp := p.rho_pos
  have z : penalty p.rho p.r^j * m ≤ Real.exp ((p.r:ℝ)/p.rate) := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (penalty_pos bp.le _)
      p.decay.2 j) mpos.le).trans ?_
    rw [← Real.exp_nat_mul]
    conv_lhs => rhs; rw [← Real.exp_log mpos]
    rw [← Real.exp_add,Real.exp_le_exp]
    field_simp
    linarith
  have y := pow_le_pow_left₀ (by positivity)
    (show 1+p.rho ≤ 2 by linarith [p.rho_bound]) (l%p.r)
  have a := y.trans (pow_le_pow_right₀ (by norm_num) (Nat.mod_lt l p.hr).le)
  have g : 1+γ+1 ≤ m*3 := by
    have t : Real.sqrt m ≤ m := by
      nlinarith [Real.sq_sqrt mpos.le,Real.sqrt_nonneg m]
    linarith
  have v := mul_le_mul_of_nonneg_left (mul_le_mul a g (by positivity) (by positivity))
    (pow_nonneg (penalty_pos bp.le p.r) j)
  have d : m^(-p.Δ/2) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hm (show -p.Δ/2 ≤ 0 by linarith [p.dp])
  have b := mul_le_mul_of_nonneg_right z (show (0:ℝ)≤2^p.r by positivity)
  unfold U
  change 2*m^(-p.Δ/2)+1 + penalty p.rho p.r^j*_ ≤ _
  linarith only [v,d,b]
end Parameters

end
end Green27.Repair
#print axioms Green27.Repair.Parameters.lengths
#print axioms Green27.Repair.Parameters.final_smooth
#print axioms Green27.Repair.Parameters.local_leak
#print axioms Green27.Repair.Parameters.vanish

end

/- 85. Green27.RepairGraph -/
section

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
open Tab
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace System
variable (g : System V E)
theorem graph_nn {h : V → V → ℝ} (p : ∀ i j, 0 ≤ h i j) (b x) : 0 ≤ g.graph b x h := by
  cases b
  · unfold graph
    simp only [Bool.false_eq_true,ite_false]
    apply sum_nonneg
    intro y _
    exact Law.pos _ fun j => by split; exact p _ _; exact le_rfl
  exact (g.draw x).pos fun _ => p _ _

theorem graph_count {B : ℝ} (bp : 1 ≤ B) (c : ∀ z, ∑ i, g.matrix i z ≤ B)
    (b x) : g.graph b x (fun _ _ => 1) ≤ B := by
  cases b
  · refine le_trans ?_ (c x)
    unfold graph
    simp only [Bool.false_eq_true,ite_false]
    apply sum_le_sum
    intro i _
    apply (g.draw i).mono
    intro j
    split_ifs <;> norm_num <;> grind
  exact (g.draw x).one.trans bp

theorem pair_sum_bound (u i j : V) : (∑ v, pairTest u v i j) ≤ 2*hit u i j := by
  have e (v) : pairTest u v i j ≤
      hit u i j * ((if i=v then (1:ℝ) else 0) + (if j=v then 1 else 0)) := by
    unfold pairTest hit
    split_ifs <;> norm_num <;> tauto
  apply (sum_le_sum (s:=univ) (fun v _ => e v)).trans
  rw [← mul_sum,sum_add_distrib]
  simp
  ring_nf
  apply le_rfl

theorem leaf_weight (b x u) :
    (∑ v, g.graph b x (pairTest u v)) ≤ 2*g.degree b x u := by
  rw [← g.graph_sum b x univ (pairTest u)]
  exact (g.graph_mono (fun i j => pair_sum_bound u i j) b x).trans
    (g.graph_scale b x 2 (hit u)).le

theorem all_edge {B : ℝ} (bp : 1 ≤ B) (c : ∀ z, ∑ i, g.matrix i z ≤ B)
    (b x) : (∑ i, ∑ j, g.graph b x (pairTest i j)) ≤ 4*B := by
  have a : ∑ i, g.degree b x i ≤ 2*B := by
    have h (u v : V) : (∑ i, hit i u v) ≤ 2 := by
      have e (i : V) : hit i u v ≤ (if u=i then 1 else 0)+(if v=i then 1 else 0) := by
        unfold hit;split_ifs <;> norm_num <;> tauto
      exact (sum_le_sum (s:=univ) (fun i _ => e i)).trans (by norm_num [sum_add_distrib])
    change ∑ i, g.graph b x (hit i) ≤ _
    rw [← g.graph_sum b x univ hit]
    apply (g.graph_mono h b x).trans
    have k := g.graph_scale b x 2 (fun _ _ => 1)
    simp only [mul_one] at k
    rw [k]
    exact mul_le_mul_of_nonneg_left (g.graph_count bp c b x) (by norm_num)
  refine (sum_le_sum (s:=univ) (fun i _ => g.leaf_weight b x i)).trans ?_
  rw [← mul_sum]
  linarith

def W (B : ℝ) (b : Bool) (x i j : V) := nV V / B * g.graph b x (pairTest i j)
theorem W_sym (B b x i j) : g.W B b x i j = g.W B b x j i := by
  have h : pairTest i j = pairTest j i := by
    funext u v; simp [pairTest,or_comm]
  unfold W
  rw [h]

theorem W_diag (B b x i) : g.W B b x i i = 0 := by
  have h (y : V) : (g.draw y).E (fun j => pairTest i i (g.u y j) (g.v y j)) = 0 := by
    rw [g.draw_eq]
    apply sum_eq_zero
    intro j _
    by_cases p : g.p y j = 0
    · rw [p,zero_mul]
    have n := (g.distinct _ _ p).2.2.2.2.2
    have a : ¬ (g.u y j=i ∧ g.v y j=i) := fun k => n (k.1.trans k.2.symm)
    simp [pairTest,a]
  have d : g.graph b x (pairTest i i) = 0 := by
    cases b
    · unfold graph
      simp only [Bool.false_eq_true,ite_false]
      apply sum_eq_zero
      intro y _
      apply le_antisymm
      · refine le_trans ?_ (h y).le
        apply Law.mono
        intro j
        split
        · exact le_rfl
        exact pair_nn i i (g.u y j) (g.v y j)
      exact Law.pos _ fun j => by split;exact pair_nn i i (g.u y j) (g.v y j);exact le_rfl
    exact h _
  unfold W;rw [d,mul_zero]
end System

open Tab
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace System
variable (g : System V E)
theorem W_basic (a : Parameters) (s : g.Spreading a.B a.σ a.τ a.r)
    (pos : 0 < nV V) (b x) :
    (∀ i j, 0 ≤ g.W a.B b x i j ∧ g.W a.B b x i j ≤ 1) ∧
    (∀ i, ∑ j, g.W a.B b x i j ≤ 2*nV V^(1/2-a.σ)) ∧
    (∑ i, ∑ j, g.W a.B b x i j ≤ 4*nV V) := by
  have bp : 0 < a.B := by linarith [a.bp]
  have hp := div_nonneg pos.le bp.le
  unfold W
  refine ⟨fun i j => ⟨mul_nonneg hp (g.graph_nn (pair_nn i j) _ _),?_⟩,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left (s.edge b x i j) hp).trans (le_of_eq ?_)
    field_simp
  · intro i
    rw [← mul_sum]
    have k := (g.leaf_weight b x i).trans (mul_le_mul_of_nonneg_left (s.degree b x i) (by norm_num))
    refine (mul_le_mul_of_nonneg_left k hp).trans (le_of_eq ?_)
    rw [show (1:ℝ)/2-a.σ=1+(-1/2-a.σ) by ring,Real.rpow_add pos,Real.rpow_one]
    field_simp
  · simp only [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (g.all_edge a.bp s.cols b x) hp).trans (le_of_eq ?_)
    field_simp

def echo (W : V → V → ℝ) (i : V) := g.graph true i W

theorem W_echo (a : Parameters) (s : g.Spreading a.B a.σ a.τ a.r)
    (pos : 0 < nV V) (b x) :
    ∑ i, g.echo (g.W a.B b x) i ≤ 4*nV V*(a.B*nV V^(-1/2+a.τ)) := by
  let W := g.W a.B b x
  have z := g.W_basic a s pos b x
  have np (i j) : 0 ≤ W i j := (z.1 i j).1
  let F := fun i j c d => W i j*pairTest i j c d
  have e (c d) : W c d ≤ ∑ i, ∑ j, F i j c d := by
    have h (i j) : 0 ≤ F i j c d := mul_nonneg (np i j) (pair_nn i j c d)
    refine le_trans ?_ (single_le_sum (f:=fun i => ∑ j, F i j c d)
      (fun _ _ => sum_nonneg fun _ _ => h _ _) (mem_univ c))
    refine le_trans ?_ (single_le_sum (f:=fun j => F c j c d) (fun _ _ => h _ _) (mem_univ d))
    simp [F,pairTest]
  refine (sum_le_sum (s:=univ) (fun i _ => g.graph_mono e true i)).trans ?_
  have eq (y : V) : g.graph true y (fun c d => ∑ i, ∑ j, F i j c d) =
      ∑ i, ∑ j, W i j*g.graph true y (pairTest i j) := by
    rw [g.graph_sum true y univ (fun i c d => ∑ j, F i j c d)]
    apply sum_congr rfl
    intro i _
    rw [g.graph_sum true y univ (F i)]
    apply sum_congr rfl
    intro j _
    exact g.graph_scale _ _ _ _
  simp_rw [eq]
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right z.2.2 (by have := a.hb; positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro j _
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (s.pairs i j) (np _ _)
end System

end
end Green27.Repair
#print axioms Green27.Repair.System.W_diag
#print axioms Green27.Repair.System.all_edge
#print axioms Green27.Repair.System.W_basic
#print axioms Green27.Repair.System.W_echo

end

/- 86. Green27.RepairStatistic -/
section

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

structure Test (W : V → V → ℝ) (f : Finset V → ℝ) : Prop where
  init : f ∅ = 0
  last : ∀ S i, f (insert i S) ≤ f S + 1
  cap : ∀ S i j, f (insert i (insert j S)) ≤ f S + 1
  inc : ∀ S, ∃ T : Finset V, T.card ≤ S.card + 1 ∧
    ∀ i j, f (insert i (insert j S)) ≤ f S +
      (W i j + (∑ y ∈ T, W y i) + ∑ y ∈ T, W y j)

def loadAt (W : V → V → ℝ) (S : Finset V) (y : V) := ∑ i ∈ S, W y i
def area (W : V → V → ℝ) (S : Finset V) := ∑ y ∈ S, loadAt W S y
def wall (W : V → V → ℝ) (K : ℝ) (S : Finset V) :=
  if ∀ y, loadAt W S y ≤ K then area W S/(4*K) else 0

structure Weights (W : V → V → ℝ) : Prop where
  pos : ∀ i j, 0 ≤ W i j
  cap : ∀ i j, W i j ≤ 1
  symm : ∀ i j, W i j = W j i
  diag : ∀ i, W i i = 0

namespace Weights
variable {W : V → V → ℝ} (w : Weights W)
include w
theorem nonneg (S) (y) : 0 ≤ loadAt W S y := sum_nonneg fun _ _ => w.pos _ _
theorem sub {S T : Finset V} (h : S ⊆ T) (x : V) : loadAt W S x ≤ loadAt W T x :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => w.pos _ _
theorem insert_load (S : Finset V) (y i) :
    loadAt W (insert i S) y ≤ loadAt W S y + W y i := by
  unfold loadAt
  by_cases e : i ∈ S
  · rw [insert_eq_of_mem e];exact le_add_of_nonneg_right (w.pos _ _)
  rw [sum_insert e,add_comm]

theorem degree_test (y : V) : Test W (fun S => loadAt W S y/2) := by
  refine ⟨by simp [loadAt],?_,?_,?_⟩
  · intro S i
    linarith [w.insert_load S y i,w.cap y i]
  · intro S i j
    linarith [w.insert_load (insert j S) y i,w.insert_load S y j,w.cap y i,w.cap y j]
  · intro S
    refine ⟨{y},by simp,?_⟩
    intro i j
    rw [sum_singleton,sum_singleton]
    linarith [w.insert_load (insert j S) y i,w.insert_load S y j,w.pos i j,w.pos y i,w.pos y j]

theorem insert_area (S : Finset V) (i) :
    area W (insert i S) ≤ area W S + 2*loadAt W S i := by
  by_cases e : i ∈ S
  · rw [insert_eq_of_mem e];linarith [w.nonneg S i]
  unfold area
  rw [sum_insert e]
  have z := sum_le_sum (s:=S) (fun y _ => w.insert_load S y i)
  rw [sum_add_distrib,show (∑ y ∈ S, W y i)=loadAt W S i from
    sum_congr rfl (fun y _ => w.symm y i)] at z
  have b := w.insert_load S i i
  rw [w.diag] at b
  linarith

theorem cut {K : ℝ} (kp : 1 ≤ K) (S : Finset V) (i) :
    wall W K (insert i S) ≤ wall W K S + 1/2 ∧
    wall W K (insert i S) ≤ wall W K S + loadAt W S i / 2 := by
  have a := w.nonneg S i
  have k : 0 < 4*K := by linarith
  by_cases h : ∀ y, loadAt W (insert i S) y ≤ K
  · have l : ∀ y, loadAt W S y ≤ K := fun y => (w.sub (subset_insert _ _) _).trans (h y)
    unfold wall
    rw [if_pos h,if_pos l]
    constructor
    · field_simp
      linarith [w.insert_area S i,l i]
    · field_simp
      nlinarith [w.insert_area S i]
  have b : 0 ≤ wall W K S := by
    unfold wall
    split
    · exact div_nonneg (sum_nonneg fun _ _ => w.nonneg _ _) k.le
    exact le_rfl
  rw [show wall W K (insert i S)=0 from if_neg h]
  constructor <;> linarith

theorem area_test {K : ℝ} (kp : 1 ≤ K) : Test W (wall W K) := by
  refine ⟨by simp [wall,area],?_,?_,?_⟩
  · intro S i; linarith [(w.cut kp S i).1]
  · intro S i j; linarith [(w.cut kp (insert j S) i).1,(w.cut kp S j).1]
  intro S
  refine ⟨S,by omega,?_⟩
  intro i j
  have e (x) : (∑ y ∈ S, W y x)=loadAt W S x := sum_congr rfl (fun y _ => w.symm _ _)
  rw [e,e]
  linarith [(w.cut kp (insert j S) i).2,(w.cut kp S j).2,w.insert_load S i j,
    w.pos i j,w.nonneg S i,w.nonneg S j]
end Weights

open Tab
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace System
variable (g : System V E)
theorem W_properties (a : Parameters) (s : g.Spreading a.B a.σ a.τ a.r)
    (pos : 0 < nV V) (b x) : Weights (g.W a.B b x) :=
  ⟨fun i j => ((g.W_basic a s pos b x).1 i j).1,
   fun i j => ((g.W_basic a s pos b x).1 i j).2,
   g.W_sym _ _ _,g.W_diag _ _ _⟩

theorem span_area (a : Parameters) (s : g.Spreading a.B a.σ a.τ a.r)
    (pos : 0 < nV V) (b x) (T : Finset V) :
    nV V*g.span b x T ≤ a.B * area (g.W a.B b x) T := by
  have p : 0 < a.B := by linarith [a.bp]
  have e (i j : V) : inside T i j ≤ ∑ u ∈ T, ∑ v ∈ T, pairTest u v i j := by
    unfold inside
    split
    · rename_i h
      refine le_trans ?_ (single_le_sum (f:=fun a => ∑ b ∈ T, pairTest a b i j)
        (fun _ _ => sum_nonneg fun _ _ => pair_nn _ _ _ _) h.1)
      exact (show 1 ≤ pairTest i j i j by simp [pairTest]).trans
        (single_le_sum (f:=fun b => pairTest i b i j) (fun _ _ => pair_nn _ _ _ _) h.2)
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => pair_nn _ _ _ _
  refine (mul_le_mul_of_nonneg_left (g.graph_mono e b x) pos.le).trans ?_
  simp_rw [g.graph_sum b x T (fun u i j => ∑ v ∈ T, pairTest u v i j),
      g.graph_sum b x T (fun v i j => pairTest _ v i j)]
  unfold area loadAt W
  simp only [← mul_sum]
  exact le_of_eq (by field_simp)
end System

end
end Green27.Repair
#print axioms Green27.Repair.Weights.degree_test
#print axioms Green27.Repair.Weights.area_test
#print axioms Green27.Repair.System.span_area

end

/- 87. Green27.RepairPotential -/
section

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
open Tab
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace System
variable (g : System V E)
def adj (b : ℝ) (f : V → ℝ) : ℕ → V → ℝ
  | 0 => fun _ => 0
  | k+1 => fun x => f x + b*g.P (adj b f k) x

theorem adj_pos {b} (bp : 0 ≤ b) {f : V → ℝ} (p : ∀ i, 0 ≤ f i) (k x) : 0 ≤ g.adj b f k x := by
  induction k generalizing x with
  | zero => exact le_rfl
  | succ k ih => rw [adj]; exact add_nonneg (p _) (mul_nonneg bp (g.P_pos ih _))

theorem adj_inc {b} (bp : 0 ≤ b) {f : V → ℝ} (p : ∀ i, 0 ≤ f i) (k x) :
    g.adj b f (k+1) x ≤ g.adj b f k x + b^k*(g.M^[k] f) x := by
  induction k generalizing x with
  | zero =>
    simp [adj,P,draw_eq]
  | succ k ih =>
    let t := g.M^[k] f
    have h : g.P (g.adj b f (k+1)) x ≤ g.P (g.adj b f k) x + b^k*g.M t x := by
      refine le_trans ?_ (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (g.le_M (g.M_iter_pos p k) x) (pow_nonneg bp k)))
      unfold P
      rw [← Law.scale,← Law.add]
      exact Law.mono _ (fun _ => ih _)
    rw [adj,show g.adj b f (k+1) x = f x + b*g.P (g.adj b f k) x by rw [adj],
      Function.iterate_succ_apply',pow_succ]
    unfold t at h
    linarith only [mul_le_mul_of_nonneg_left h bp]

theorem adj_cap {b} (bp : 1 ≤ b) {f : V → ℝ} (up : ∀ x, f x ≤ b) (k x) :
    1 + g.adj b f k x ≤ (2*b)^k := by
  have pb : 0 ≤ b := by linarith
  induction k generalizing x with
  | zero => simp [adj]
  | succ k ih =>
    have a := one_le_pow₀ (n:=k) (show 1 ≤ 2*b by linarith)
    have h : g.P (g.adj b f k) x ≤ (2*b)^k-1 :=
      ((g.draw x).mono (g:=fun _ => (2*b)^k-1)
        (fun j => by linarith [ih (g.y x j)])).trans (const_le _ (by linarith))
    rw [adj,pow_succ]
    nlinarith [up x]

structure Potential (Φ : Finset V → ℝ) (b d : ℝ) (r N : ℕ) (f : V → ℝ) : Prop where
  pos : ∀ S, 0 ≤ Φ S
  init : Φ ∅ = 1
  last : ∀ S i, Φ (insert i S) ≤ b * Φ S
  pair : ∀ S i j, Φ (insert i (insert j S)) ≤ b * Φ S
  fp : ∀ x, 0 ≤ f x
  fu : ∀ x, f x ≤ b
  next : ∀ S : Finset V, S.card ≤ N → ∀ x,
      (g.draw x).E (fun e => Φ (insert (g.u x e) (insert (g.v x e) S))) ≤ Φ S * (1+f x)
  drift : ∀ x, b^r*(g.M^[r] f) x ≤ d

variable {Φ : Finset V → ℝ} {b d : ℝ} {r N : ℕ} {f : V → ℝ}

theorem pot_step (bp : 1 ≤ b) (dp : 0 ≤ d)
    (h : g.Potential Φ b d r N f) {S} (sz : S.card ≤ N) (x) :
    (g.draw x).E (fun e => Φ (insert (g.u x e) (insert (g.v x e) S)) *
      (1+g.adj b f r (g.y x e))) ≤ Φ S * ((1+d)*(1+g.adj b f r x)) := by
  have p := zero_le_one.trans bp
  let F := fun e => Φ (insert (g.u x e) (insert (g.v x e) S))
  have e : (g.draw x).E (fun i => F i * g.adj b f r (g.y x i)) ≤ b*Φ S*g.P (g.adj b f r) x := by
    unfold P
    rw [← Law.scale]
    exact Law.mono _ (fun j => mul_le_mul_of_nonneg_right (h.pair _ _ _) (g.adj_pos p h.fp _ _))
  simp only [mul_add,mul_one,Law.add]
  refine (add_le_add (h.next _ sz x) e).trans ?_
  have a := g.adj_inc p h.fp r x
  rw [adj] at a
  have y := h.drift x
  have z := mul_nonneg dp (g.adj_pos p h.fp r x)
  have c : f x+b*g.P (g.adj b f r) x ≤ d+g.adj b f r x+d*g.adj b f r x := by linarith
  linarith only [mul_le_mul_of_nonneg_left c (h.pos S)]
end System

open Tab
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace System
variable (g : System V E)
variable {Φ : Finset V → ℝ} {b d : ℝ} {r N : ℕ} {f : V → ℝ}

theorem tail_mean (k : ℕ) (x) (F : Tree V E → ℝ) :
    (g.sample (Shape.tail (k+1)) x).E F =
    (g.draw x).E fun e => (g.sample (Shape.tail k) (g.y x e)).E fun t =>
       F (.node x e t (.tip (g.u x e)) (.tip (g.v x e))) := by
  rw [Shape.tail,node_mean]
  simp only [sample,Law.single]

theorem pot_tail (bp : 1 ≤ b) (dp : 0 ≤ d)
    (h : g.Potential Φ b d r N f) (k x) {S : Finset V} (cap : S.card + (2*k+1) ≤ N) :
    (g.sample (Shape.tail k) x).E (fun t => Φ (t.sup ∪ S)) ≤
      (1+d)^k*b*(Φ S*(1+g.adj b f r x)) := by
  have p := zero_le_one.trans bp
  induction k generalizing S x with
  | zero =>
    simp only [Shape.tail,sample,Law.single,Tree.sup,singleton_union,pow_zero,one_mul]
    have a := h.last S x
    have v := mul_nonneg (h.pos S) (g.adj_pos p h.fp r x)
    exact a.trans (mul_le_mul_of_nonneg_left (by linarith) p)
  | succ k ih =>
    rw [tail_mean]
    have e := mul_le_mul_of_nonneg_left (g.pot_step bp dp h (S:=S) (by omega) x)
      (show 0 ≤ (1+d)^k*b by positivity)
    refine le_trans ?_ (e.trans (le_of_eq (by rw [pow_succ];ring)))
    rw [← Law.scale]
    apply Law.mono
    intro j
    simp only [Tree.sup,union_assoc,singleton_union,insert_union]
    apply ih
    have z := card_insert_le (g.u x j) (insert (g.v x j) S)
    have y := card_insert_le (g.v x j) S
    omega

theorem pot_tree (bp : 1 ≤ b) (dp : 0 ≤ d)
    (h : g.Potential Φ b d r N f) (l k x) {S : Finset V}
    (cap : S.card + (Shape.plan k l).tips ≤ N) :
    (g.policy k l x).E (fun t => Φ (t.sup ∪ S)) ≤
      ((1+d)^l*b*(2*b)^r)^(3^k)*Φ S := by
  have pb := zero_le_one.trans bp
  let C := (1+d)^l*b*(2*b)^r
  have cp : 0 ≤ C := by unfold C; positivity
  induction k generalizing x S with
  | zero =>
    rw [Shape.plan,Shape.full,Shape.tips_steps,Shape.tail_steps] at cap
    rw [pow_zero,pow_one]
    refine (g.pot_tail bp dp h l x cap).trans ?_
    rw [mul_assoc ((1+d)^l*b),mul_comm _ (Φ S)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (g.adj_cap bp h.fu r x)
      (h.pos S)) (by positivity)
  | succ k ih =>
    let a := Shape.plan k l
    let D := C^(3^k)
    have pd : 0 ≤ D := pow_nonneg cp _
    have eq : Shape.plan (k+1) l = Shape.node a a a := by rw [Shape.plan,Shape.full]; rfl
    rw [policy,eq,node_mean]
    rw [eq,Shape.tips] at cap
    rw [pow_succ (3:ℕ),pow_mul]
    refine le_trans ?_ (const_le (g.draw x) (show 0 ≤ D^3*Φ S from
      mul_nonneg (pow_nonneg pd _) (h.pos S)))
    apply Law.mono
    intro e
    rw [show D^3*Φ S = D*(D*(D*Φ S)) by ring]
    have m := ih (g.y x e) (S:=S) (by change S.card + a.tips ≤ N; omega)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m pd) pd)
    rw [← Law.scale,← Law.scale]
    apply (g.support a _).le
    intro t ht
    have t1 := Shape.bound a ht
    have m1 := ih (g.u x e) (S:=t.sup ∪ S) (by
      change _ + a.tips ≤ N; have := card_union_le t.sup S; omega)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left m1 pd)
    rw [← Law.scale]
    apply (g.support a _).le
    intro j hj
    have t2 := Shape.bound a hj
    have eq' (v : Tree V E) : (Tree.node x e t j v).sup ∪ S =
       v.sup ∪ (j.sup ∪ (t.sup ∪ S)) := by rw [Tree.sup];ac_rfl
    simp_rw [eq']
    apply ih
    change _ + a.tips ≤ N
    have := card_union_le t.sup S
    have := card_union_le j.sup (t.sup ∪ S)
    omega
end System

end
end Green27.Repair
#print axioms Green27.Repair.System.pot_step
#print axioms Green27.Repair.System.pot_tail
#print axioms Green27.Repair.System.pot_tree

end

/- 88. Green27.RepairStep -/
section

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
open Tab
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace System
variable (g : System V E)
theorem marginal (F : V → ℝ) (x) :
    (g.draw x).E (fun j => F (g.u x j) + F (g.v x j)) =
      ∑ i, g.degree true x i * F i := by
  have eq (i) : g.degree true x i = ∑ e, g.p x e * hit i (g.u x e) (g.v x e) := rfl
  simp only [eq,sum_mul,g.draw_eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases p : g.p x j=0
  · simp [p]
  have n := (g.distinct _ _ p).2.2.2.2.2
  have h (i) : hit i (g.u x j) (g.v x j) =
        (if g.u x j=i then 1 else 0)+(if g.v x j=i then 1 else 0) := by
    unfold hit; split_ifs <;> norm_num <;> grind
  simp [h,add_mul,mul_add,mul_ite,ite_mul,sum_add_distrib]

def contact (a : Parameters) (n : ℕ) (m : ℝ) :=
  ((n:ℝ)+1)*(a.B*m^(-1/2-a.σ)*(2*m^(1/2-a.σ)))

theorem low_contact (a : Parameters) (sp : g.Spreading a.B a.σ a.τ a.r)
    {W : V → V → ℝ} (w : Weights W) (ww : ∀ y, ∑ j, W y j ≤ 2*nV V^(1/2-a.σ))
    {N : ℕ} (T : Finset V) (sz : T.card ≤ N+1) (x : V) :
    (g.draw x).E (fun e => (∑ y ∈ T, W y (g.u x e)) + ∑ y ∈ T, W y (g.v x e)) ≤
      contact a N (nV V) := by
  have ap := a.hb
  have p : 0 ≤ nV V := Nat.cast_nonneg _
  rw [g.marginal (fun z => ∑ y ∈ T, W y z)]
  simp only [mul_sum]
  rw [sum_comm]
  have u (y : V) :
      ∑ i, g.degree true x i * W y i ≤ a.B*nV V^(-1/2-a.σ)*(2*nV V^(1/2-a.σ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ww y) (by positivity))
    rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (sp.degree _ _ _) (w.pos y i)
  have e := sum_le_card_nsmul T (fun y => ∑ i, g.degree true x i * W y i) _ (fun y _ => u y)
  rw [nsmul_eq_mul] at e
  exact e.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast sz : (T.card:ℝ) ≤ (N:ℝ)+1)
    (by positivity))

theorem tilt {t f₁ f₂ c : ℝ} (tp : 1 ≤ t) (l : f₂ ≤ f₁+1) (q : f₂ ≤ f₁+c)
    (cp : 0 ≤ c) : t^f₂ ≤ t^f₁*(1+t^2*c) := by
  by_cases h : f₂ ≤ f₁
  · exact (Real.rpow_le_rpow_of_exponent_le tp h).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  have p : 0 < t := lt_of_lt_of_le zero_lt_one tp
  let d := f₂-f₁
  have z : 0 ≤ d := by unfold d;linarith
  have cap : t^d ≤ t := (Real.rpow_le_rpow_of_exponent_le tp
    (show d ≤ 1 by unfold d;linarith)).trans (by rw [Real.rpow_one])
  have a := Real.add_one_le_exp (-(Real.log t*d))
  rw [Real.exp_neg,← Real.rpow_def_of_pos p,← one_div,le_div_iff₀ (by positivity)] at a
  have b : Real.log t*d ≤ t*c :=
    mul_le_mul ((Real.log_le_sub_one_of_pos p).trans (by linarith))
      (by unfold d;linarith) z p.le
  have e := mul_le_mul b cap (by positivity) (by positivity)
  rw [show t^f₂=t^f₁*t^d by rw [← Real.rpow_add p];unfold d; ring_nf]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [a,e]
end System

open Tab
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace System
variable (g : System V E)
def feeW (W : V → V → ℝ) (b z : ℝ) (x : V) := min b (b^2*(g.echo W x+z))

theorem make_potential (a : Parameters) (sp : g.Spreading a.B a.σ a.τ a.r)
    {W : V → V → ℝ} (w : Weights W) (ww : ∀ y, ∑ j, W y j ≤ 2*nV V^(1/2-a.σ))
    {N : ℕ} {F : Finset V → ℝ} (h : Test W F) {b d : ℝ} (bp : 1 ≤ b)
    (drift : ∀ x, b^a.r*(g.M^[a.r] (g.feeW W b (contact a N (nV V)))) x ≤ d) :
    g.Potential (fun S => b^(F S)) b d a.r N (g.feeW W b (contact a N (nV V))) := by
  have pp := lt_of_lt_of_le zero_lt_one bp
  have z := a.hb
  have np : 0 ≤ nV V := Nat.cast_nonneg _
  have c : 0 ≤ contact a N (nV V) := by unfold contact;positivity
  have upper {S T} (e : F T ≤ F S+1) : b^(F T) ≤ b*b^(F S) :=
    (Real.rpow_le_rpow_of_exponent_le bp e).trans (by rw [Real.rpow_add pp,Real.rpow_one,mul_comm])
  refine ⟨fun S => by positivity,by simp [h.init],
    fun S i => upper (h.last S i),fun S i j => upper (h.cap S i j),?_,
    fun _ => min_le_left _ _,fun S sz x => ?_,drift⟩
  · exact fun x => le_min pp.le (mul_nonneg (sq_nonneg _)
      (add_nonneg (g.graph_nn w.pos _ _) c))
  obtain ⟨T,ht,e⟩ := h.inc S
  let C := contact a N (nV V)
  let v := fun j => (∑ y ∈ T, W y (g.u x j)) + ∑ y ∈ T, W y (g.v x j)
  let k := fun j => W (g.u x j) (g.v x j)
  let L := fun j => b^(F (insert (g.u x j) (insert (g.v x j) S)))
  have a1 : (g.draw x).E L ≤ b^(F S)*(1+b) := by
    refine le_trans ((g.draw x).mono (g:=fun _ => b*b^(F S))
      (fun j => upper (h.cap _ _ _))) ?_
    exact (const_le _ (by positivity)).trans (by linarith [Real.rpow_pos_of_pos pp (F S)])
  have a2 : (g.draw x).E L ≤ b^(F S)*(1+b^2*(g.echo W x+C)) := by
    have step (j) : L j ≤ b^(F S)*(1+b^2*(k j+v j)) := by
      unfold L
      refine tilt bp (h.cap _ _ _) ?_ ?_
      · unfold k v
        rw [← add_assoc (W _ _)]
        exact e _ _
      · exact add_nonneg (w.pos _ _) (add_nonneg (sum_nonneg fun _ _ => w.pos _ _)
          (sum_nonneg fun _ _ => w.pos _ _))
    refine ((g.draw x).mono step).trans ?_
    rw [Law.scale,Law.add,Law.scale,Law.add]
    exact mul_le_mul_of_nonneg_left (add_le_add (g.draw x).one
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (g.low_contact a sp w ww T (by omega) x)) (sq_nonneg _))) (by positivity)
  unfold feeW
  rcases le_total b (b^2*(g.echo W x+C)) with h1|h1
  · rw [min_eq_left h1]; exact a1
  rw [min_eq_right h1]
  exact a2
end System

end
end Green27.Repair
#print axioms Green27.Repair.System.marginal
#print axioms Green27.Repair.System.low_contact
#print axioms Green27.Repair.System.tilt
#print axioms Green27.Repair.System.make_potential

end

/- 89. Green27.RepairDrift -/
section

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
open Tab
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
open System
namespace Parameters
variable (a : Parameters) {m : ℝ}
def tiny := a.inc/((a.r:ℝ)+2)
def bet (m : ℝ) := m^a.tiny
def drift (m : ℝ) := m^(-a.Δ/2)
def size (V : Type) [Fintype V] := 3^a.r*(2*a.L V+1)
theorem tiny_pos : 0 < a.tiny := div_pos a.ip (by positivity)
theorem tiny_le : a.tiny ≤ a.inc := by
  unfold tiny
  rw [div_le_iff₀ (by positivity)]
  nlinarith [a.ip,Nat.cast_nonneg a.r (α:=ℝ)]

theorem bet_power (h : a.ready m) : At m (a.bet m ^ a.r * a.bet m ^ 2) a.inc := by
  have p := h.1.pos
  unfold bet
  refine ⟨by positivity,?_⟩
  rw [← pow_add,← Real.rpow_mul_natCast p.le,Nat.cast_add,Nat.cast_ofNat,tiny,
    div_mul_cancel₀ _ (by positivity)]

theorem sz (h : a.ready (nV V)) : At (nV V) (a.size V) (7*a.inc) := by
  have e := (a.lengths h).2
  unfold size L
  push_cast
  exact e

theorem drift_bound (h : a.ready m) {N : ℕ} (sz : At m N (7*a.inc)) :
    a.bet m ^ a.r * (a.bet m ^ 2 * (a.B*m^(-1/2-a.σ) * (4*m*(a.B*m^(-1/2+a.τ))) +
      (3:ℝ)^a.r * contact a N m)) ≤ a.drift m := by
  have s := h.1
  have u := a.ip
  have one := s.const (x:=1) (by norm_num) (by norm_num)
  have two := s.const (x:=2) (by norm_num) le_rfl
  have four : At m 4 (a.inc+a.inc) := by rw [show (4:ℝ)=2*2 by norm_num]; exact two.mul two s
  have b : At m a.B a.inc := ⟨by linarith [a.bp],by linarith [h.2.1]⟩
  have three : At m ((3:ℝ)^a.r) a.inc := ⟨by positivity,h.2.2.2⟩
  have mp : At m m 1 := ⟨s.pos.le,by rw [Real.rpow_one]⟩
  have z := b.mul (s.power (-1/2-a.σ)) s
  have x := z.mul ((four.mul mp s).mul (b.mul (s.power (-1/2+a.τ)) s) s) s
  have n := sz.add one s (c:=8*a.inc) (by linarith) (by linarith)
  have y := three.mul (n.mul (z.mul (two.mul (s.power (1/2-a.σ)) s) s) s) s
  have v := x.add y s (c:=-a.Δ+13*a.inc)
    (by unfold Δ;linarith) (by unfold Δ; linarith [a.ht,a.gap])
  rw [← mul_assoc]
  exact (((a.bet_power h).mul v s).up s (b:=-a.Δ/2)
    (by unfold inc; linarith [a.dp])).2

theorem drift_exp (h : a.ready m) : (1+a.drift m)^(lengthAt a.rate m) ≤ 2 := by
  have mp := h.1.pos
  have e := ((a.lengths h).1.sub (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one)).mul
    (h.1.power (-a.Δ/2)) h.1
  have b := (e.mul (h.1.const (x:=2) (by norm_num) le_rfl) h.1).up h.1
    (b:=0) (by unfold inc;linarith [a.dp])
  have c := b.2
  rw [Real.rpow_zero] at c
  have dp : 0 ≤ a.drift m := Real.rpow_nonneg mp.le _
  apply (Real.log_le_log_iff (by positivity) (by norm_num)).mp
  rw [Real.log_pow]
  have v := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
  rw [Real.log_inv] at v
  have t := Real.log_le_sub_one_of_pos (show 0 < 1+a.drift m by linarith)
  unfold drift at *
  linarith only [v,c,mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (lengthAt a.rate m) (α:=ℝ))]
end Parameters

end
end Green27.Repair
#print axioms Green27.Repair.Parameters.drift_bound
#print axioms Green27.Repair.Parameters.drift_exp

end

/- 90. Green27.RepairCollision -/
section

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
open Tab
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace System
variable (g : System V E)
def bad (S : Finset V) (t : Tree V E) : ℝ :=
  if t.clean ∧ Disjoint t.sup S then 0 else 1
theorem bad_nn (S : Finset V) (t : Tree V E) : 0 ≤ bad S t := by
  unfold bad; split <;> norm_num

theorem bad_add (S : Finset V) (x : V) (e : E) (s t w : Tree V E) :
    bad S (.node x e s t w) ≤ bad S s + bad (s.sup ∪ S) t +
      bad (t.sup ∪ (s.sup ∪ S)) w := by
  have z : bad S (Tree.node x e s t w) ≤ 1 := by unfold bad;split <;> norm_num
  by_cases a : s.clean ∧ Disjoint s.sup S
  · by_cases b : t.clean ∧ Disjoint t.sup (s.sup ∪ S)
    · by_cases c : w.clean ∧ Disjoint w.sup (t.sup ∪ (s.sup ∪ S))
      · have r : (Tree.node x e s t w).clean ∧ Disjoint (Tree.node x e s t w).sup S := by
          simp only [Tree.clean, Tree.sup,disjoint_union_left,disjoint_union_right] at *
          exact ⟨⟨a.1,b.1,c.1,b.2.1.symm,c.2.2.1.symm,c.2.1.symm⟩,⟨a.2,b.2.2⟩,c.2.2.2⟩
        simp only [bad,if_pos r,if_pos a,if_pos b,if_pos c,add_zero,le_refl]
      simp only [bad,if_pos a,if_pos b,if_neg c,zero_add] at *
      exact z
    have k : bad (s.sup ∪ S) t = 1 := if_neg b
    linarith [bad_nn S s,bad_nn (t.sup ∪ (s.sup ∪ S)) w]
  have k : bad S s = 1 := if_neg a
  linarith [bad_nn (s.sup ∪ S) t,bad_nn (t.sup ∪ (s.sup ∪ S)) w]

def flag (S : Finset V) (i : V) : ℝ := if i ∈ S then 1 else 0
theorem flag_nn (S : Finset V) (i) : 0 ≤ flag S i := by unfold flag;split <;> norm_num

theorem bad_step (S : Finset V) (x : V) (e : E) (t : Tree V E) (u v : V) (n : u ≠ v) :
    bad S (.node x e t (.tip u) (.tip v)) ≤
      flag S u + flag S v + bad (insert u (insert v S)) t := by
  have cap : bad S (Tree.node x e t (.tip u) (.tip v)) ≤ 1 := by
    unfold bad; split <;> norm_num
  by_cases a : u ∈ S
  · rw [flag,if_pos a]; linarith [flag_nn S v,bad_nn (insert u (insert v S)) t]
  by_cases b : v ∈ S
  · rw [show flag S v = 1 from if_pos b];linarith [flag_nn S u,bad_nn (insert u (insert v S)) t]
  by_cases c : t.clean ∧ Disjoint t.sup (insert u (insert v S))
  · have r : (Tree.node x e t (.tip u) (.tip v)).clean ∧
        Disjoint (Tree.node x e t (.tip u) (.tip v)).sup S := by
      simp [Tree.clean,Tree.sup,disjoint_union_left,disjoint_insert_right,a,b,n] at c ⊢
      tauto
    simp [bad,r,c,flag,a,b]
  simp only [bad,if_neg c,flag,if_neg a,if_neg b,zero_add] at *
  exact cap

theorem flag_sum {d : ℝ} (h : ∀ x y, g.matrix x y ≤ d)
    {N : ℕ} {S : Finset V} (z : S.card ≤ N) (p : 0 ≤ d) (x) :
    g.M (flag S) x ≤ N*d := by
  rw [← g.apply_matrix]
  simp only [flag,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
  refine (sum_le_sum (s:=S) (fun i _ => h x i)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast z) p
end System

open Tab
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace System
variable (g : System V E)
theorem collide_tail {d : ℝ} (p : 0 ≤ d) (h : ∀ x y, g.matrix x y ≤ d)
    (N : ℕ) (k : ℕ) (x) {S : Finset V} (cap : S.card+(2*(k+1)+1) ≤ N) :
    (g.sample (Shape.tail (k+1)) x).E (bad S) ≤ ((k:ℝ)+1)*(N*d) := by
  induction k generalizing x S with
  | zero =>
    rw [Nat.cast_zero,zero_add (1:ℝ),one_mul,tail_mean]
    refine le_trans ?_ (g.flag_sum h (N:=N) (S:=S) (by omega) p x)
    unfold M
    rw [g.draw_eq,g.draw_eq]
    apply sum_le_sum
    intro j _
    by_cases t : g.p x j = 0
    · simp [t]
    apply mul_le_mul_of_nonneg_left _ (g.nonneg _ _)
    obtain ⟨_,_,_,yu,yv,uv⟩ := g.distinct _ _ t
    simp only [Shape.tail,sample,Law.single]
    have e : bad (insert (g.u x j) (insert (g.v x j) S)) (Tree.tip (E:=E) (g.y x j)) =
        flag S (g.y x j) := by
      simp [bad,Tree.clean,Tree.sup,yu,yv,flag,ite_not]
    linarith only [e,bad_step S x j (.tip (g.y x j)) _ _ uv]
  | succ k ih =>
    rw [tail_mean,Nat.cast_succ,add_mul,one_mul,add_comm _ ((N:ℝ)*d)]
    have c := const_le (g.draw x) (show 0 ≤ ((k:ℝ)+1)*(N*d) by positivity)
    refine le_trans ?_ (add_le_add (g.flag_sum h (N:=N) (S:=S) (by omega) p x) c)
    unfold M
    rw [← Law.add,g.draw_eq,g.draw_eq]
    apply sum_le_sum
    intro j _
    by_cases t : g.p x j = 0
    · simp [t]
    apply mul_le_mul_of_nonneg_left _ (g.nonneg _ _)
    have f := ih (g.y x j) (S:=insert (g.u x j) (insert (g.v x j) S)) (by
      have := card_insert_le (g.u x j) (insert (g.v x j) S)
      have := card_insert_le (g.v x j) S
      omega)
    refine le_trans ?_ (add_le_add (const_le (g.sample (Shape.tail (k+1)) (g.y x j)) (add_nonneg
      (add_nonneg (flag_nn S _) (flag_nn S _)) (flag_nn S _))) f)
    rw [← Law.add]
    apply Law.mono
    intro w
    linarith only [flag_nn S (g.y x j), bad_step S x j w _ _ (g.distinct _ _ t).2.2.2.2.2]
end System

end
end Green27.Repair
#print axioms Green27.Repair.System.bad_add
#print axioms Green27.Repair.System.bad_step
#print axioms Green27.Repair.System.flag_sum
#print axioms Green27.Repair.System.collide_tail

end

/- 91. Green27.RepairTail -/
section

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
open Tab
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
open System
namespace Parameters
variable (a : Parameters)
def budget := 2*(a.r+1)*(3^a.r)
def level := (a.budget:ℝ)+6/a.tiny
theorem level_pos : 0 < a.level := by
  have := a.tiny_pos
  unfold level
  positivity

theorem level_power {m : ℝ} (p : 0 < m) :
    a.bet m^a.level = a.bet m^a.budget * m^6 := by
  unfold level bet
  rw [Real.rpow_add (by positivity),Real.rpow_natCast,← Real.rpow_mul p.le,
      mul_div_cancel₀ _ a.tiny_pos.ne']
  norm_num

theorem budget_bound (h : a.ready (nV V)) (t : 2 ≤ a.bet (nV V)) :
    ((1+a.drift (nV V))^a.L V * a.bet (nV V) *
      (2*a.bet (nV V))^a.r)^(3^a.r) ≤ a.bet (nV V)^a.budget := by
  have p : 0 < a.bet (nV V) := by linarith
  have d : 0 ≤ a.drift (nV V) := Real.rpow_nonneg h.1.pos.le _
  unfold budget
  rw [pow_mul,pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity : 0 ≤ 2*a.bet (nV V))
    (show 2*a.bet (nV V) ≤ a.bet (nV V)^2 by nlinarith) (a.r+1))
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (a.drift_exp h) p.le) (by positivity)
end Parameters

open Tab
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace System
variable (g : System V E)
theorem fee_bound (a : Parameters) (sp : g.Spreading a.B a.σ a.τ a.r)
    (h : a.ready (nV V)) (b x i) :
    let t := a.bet (nV V)
    let W := g.W a.B b x
    t^a.r*(g.M^[a.r] (g.feeW W t (contact a (a.size V) (nV V)))) i ≤ a.drift (nV V) := by
  intro t W
  let c := contact a (a.size V) (nV V)
  have m := h.1.pos
  have p : 0 < t := Real.rpow_pos_of_pos m _
  have bp := a.hb
  have cp : 0 ≤ c := by unfold c contact; positivity
  have np (y) : 0 ≤ g.power a.r i y :=
    g.M_iter_pos (f:=fun j => if y=j then 1 else 0) (fun _ => by split <;> norm_num) _ _
  have ee : ∀ y, 0 ≤ g.echo W y := fun y =>
    g.graph_nn (g.W_properties a sp m b x).pos _ _
  have cut := g.smooth (by positivity) sp.spread ee (g.W_echo a sp m b x) i
  have cap := g.iterate_cap (f:=fun _ => c) cp (fun _ => le_rfl) a.r i
  refine le_trans ?_ (a.drift_bound h (a.sz h))
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg p.le _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add cut cap) (sq_nonneg t))
  rw [← g.power_apply,← g.power_apply,← g.power_apply,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun y _ => ?_
  exact (mul_le_mul_of_nonneg_left (min_le_right t (t^2*(g.echo W y+c))) (np y)).trans
    (le_of_eq (by ring))
end System

open Tab
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace System
variable (g : System V E)
def high (a : Parameters) (F : Finset V → ℝ) (t : Tree V E) : ℝ :=
  if a.level < F t.sup then 1 else 0

theorem high_nn (a : Parameters) (F : Finset V → ℝ) (t : Tree V E) :
    0 ≤ high a F t := by unfold high; split <;> norm_num

theorem high_bound (a : Parameters) (sp : g.Spreading a.B a.σ a.τ a.r)
    (h : a.ready (nV V)) (hp : 2 ≤ a.bet (nV V)) (b x)
    {F : Finset V → ℝ} (w : Test (g.W a.B b x) F) (i : V) :
    (g.policy a.r (a.L V) i).E (high a F) ≤ 1/(nV V)^6 := by
  have m := h.1.pos
  have p : 0 < a.bet (nV V) := by linarith
  have v : 1 ≤ a.bet (nV V) := by linarith
  have pot := g.make_potential a sp (g.W_properties a sp m b x)
    (g.W_basic a sp m b x).2.1 w v (d:=a.drift (nV V)) (g.fee_bound a sp h b x)
  have ev := g.pot_tree v (show 0 ≤ a.drift (nV V) from Real.rpow_nonneg m.le _)
    pot (a.L V) a.r i (S:=∅) (by simp [Shape.count,Parameters.size])
  simp only [union_empty,w.init,Real.rpow_zero,mul_one] at ev
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos p a.level)
  rw [← Law.scale]
  refine le_trans ?_ ((ev.trans (a.budget_bound h hp)).trans ?_)
  · apply Law.mono
    intro t
    unfold high
    split
    · rw [mul_one]
      exact Real.rpow_le_rpow_of_exponent_le v (by assumption : a.level < F t.sup).le
    rw [mul_zero]; positivity
  rw [a.level_power m]
  exact le_of_eq (by field_simp)
end System

end
end Green27.Repair
#print axioms Green27.Repair.Parameters.level_power
#print axioms Green27.Repair.Parameters.budget_bound
#print axioms Green27.Repair.System.fee_bound
#print axioms Green27.Repair.System.high_bound

end

/- 92. Green27.RepairUnion -/
section

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
open System
namespace Parameters
variable (a : Parameters)
def cutoff := a.B * (8*a.level^2)
theorem cutoff_pos : 0 < a.cutoff := by
  have := a.level_pos
  have := a.hb
  unfold cutoff; positivity
theorem level_one : 1 ≤ a.level := by
  have p : 0 < a.budget := by unfold budget;positivity
  have e : (1:ℝ) ≤ a.budget := by exact_mod_cast p
  exact e.trans (le_add_of_nonneg_right (by have := a.tiny_pos; positivity))
end Parameters
open Tab
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace System
variable (g : System V E)
def probe (a : Parameters) (j : Bool × V × Option V) : Finset V → ℝ :=
  match j.2.2 with
  | none => wall (g.W a.B j.1 j.2.1) (2*a.level)
  | some y => fun S => loadAt (g.W a.B j.1 j.2.1) S y/2

theorem probes_suffice (a : Parameters) (sp : g.Spreading a.B a.σ a.τ a.r)
    (p : 0 < nV V) {S : Finset V} (h : ∀ j, g.probe a j S ≤ a.level) :
    g.SparseLeaves a.cutoff S := by
  intro b x
  have e (y : V) : loadAt (g.W a.B b x) S y ≤ 2*a.level := by
    have t : loadAt (g.W a.B b x) S y/2 ≤ a.level := h (b,x,some y)
    linarith
  have f : wall (g.W a.B b x) (2*a.level) S ≤ a.level := h (b,x,none)
  rw [wall,if_pos e,div_le_iff₀ (by linarith [a.level_pos])] at f
  exact (g.span_area a sp p b x S).trans (mul_le_mul_of_nonneg_left
    (by linarith only [f] : area (g.W a.B b x) S ≤ 8*a.level^2) (by linarith [a.bp]))

theorem union_small {m : ℝ} (h : 4 ≤ m) :
    2*(m*(m+1))*(1/m^6) ≤ 1/8 := by
  have p : 0 < m := by linarith
  have a := pow_le_pow_left₀ (by norm_num) h 4
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right a (sq_nonneg m),show m ≤ m^2 by nlinarith]

theorem sparse_loss (a : Parameters) (sp : g.Spreading a.B a.σ a.τ a.r)
    (h : a.ready (nV V)) (hp : 2 ≤ a.bet (nV V)) (hp' : 4 ≤ nV V) (i : V) :
    massOf (g.policy a.r (a.L V) i) (fun t => ¬g.SparseLeaves a.cutoff t.sup) ≤ 1/8 := by
  let p := g.policy a.r (a.L V) i
  let f := fun j => high (E:=E) a (g.probe a j)
  have u (j) : p.E (f j) ≤ 1/(nV V)^6 := by
    obtain ⟨b,x,y⟩ := j
    have w := g.W_properties a sp h.1.pos b x
    apply g.high_bound a sp h hp b x
    cases y with
    | none => exact w.area_test (K:=2*a.level) (by linarith [a.level_one])
    | some y => exact w.degree_test y
  unfold massOf
  refine le_trans (p.mono (g:=fun t => ∑ j, f j t) ?_) ?_
  · intro t
    have nn (j) (_ : j ∈ univ) : 0 ≤ f j t := high_nn _ _ _
    unfold keep
    split
    · rename_i bad
      obtain ⟨j,hj⟩ := not_forall.mp (mt (g.probes_suffice a sp h.1.pos) bad)
      refine le_trans ?_ (single_le_sum nn (mem_univ j))
      exact le_of_eq (if_pos (lt_of_not_ge hj)).symm
    exact sum_nonneg nn
  rw [p.sum univ f]
  refine (sum_le_sum (s:=univ) (fun j _ => u j)).trans ?_
  simpa only [sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_option,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,nV] using union_small hp'
end System

end
end Green27.Repair
#print axioms Green27.Repair.System.probes_suffice
#print axioms Green27.Repair.System.sparse_loss

end

/- 93. Green27.RepairMoment -/
section

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
open Tab
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace System
variable (g : System V E)
theorem weighted_bound (a : Parameters) (sp : g.Spreading a.B a.σ a.τ a.r)
    (h : a.ready (nV V)) {E₀ : ℝ} (pos : 0 < E₀)
    {T} (ht : T.card ≤ 3^a.r*(2*a.L V+1)) (ok : g.SparseLeaves E₀ T)
    (x : V) :
    g.excess (Shape.plan a.r (a.L V)) (factors T (a.eta E₀*Real.sqrt (nV V))) x ≤
      amp a.U a.r * nV V^(-a.Δ/2) := by
  let m := nV V
  let γ := a.eta E₀ * Real.sqrt m
  let f := factors T γ
  have big := h.1
  have cp : At m T.card (7*a.inc) := by
    apply (a.lengths h).2.sub (Nat.cast_nonneg _)
    change (T.card:ℝ) ≤ (3:ℝ)^a.r * (2 * ↑(a.L V) + 1)
    exact_mod_cast ht
  obtain ⟨pp,l,e⟩ := a.eta_ok pos
  have gp : 0 ≤ γ := mul_nonneg pp.le (Real.sqrt_nonneg _)
  have gu : γ ≤ Real.sqrt m := mul_le_of_le_one_left (Real.sqrt_nonneg _) l
  have c : At m γ (1/2) := (a.root_cost h).sub gp gu
  have fc := factor_ge T gp
  have rc (b i) : g.graph b i (extra f) ≤ a.rho :=
    (g.perturb sp gp ok big.pos b i).trans (a.local_leak h pos cp)
  have leak : ∀ i, g.leak f i ≤ a.rho := rc true
  let expn := 1/2 + a.τ + 16*a.inc
  have v := ((g.leak_sum sp gp T).trans (a.big_leak h cp c).2)
  have z : ∑ x, (f x - 1) ≤ m^expn := by
    have eq (y : V) : f y-1 = if y ∈ T then γ else 0 := by
      unfold f factors; split <;> ring
    simp_rw [eq]
    rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
    exact ((cp.mul c big).up big (by unfold expn; linarith [a.ht,a.ip])).2
  have smooth' (k : ℕ) (kl : k ≤ a.L V) (y : V) :
      (g.M^[a.r]) (g.path f k) y ≤ m^(-a.Δ/2) := by
    have t := big.power expn
    have b := g.path_total fc a.bp a.rho_pos.le t.1 (g.by_columns sp.cols) (rc false)
      v z k
    have u := a.final_smooth h kl a.rho_pos.le (show a.rho ≤ 1 by linarith [a.rho_bound]) t
    have bp := a.bp
    have mp := big.pos
    exact (g.smooth (by positivity) sp.spread (g.path_pos fc k) b y).trans u
  have cap (y : V) : g.path f (a.L V) y ≤ a.U := by
    have start : ∀ x, f x ≤ 1+γ := by
      intro i; unfold f factors;split <;> linarith
    have r := g.blocks fc a.rho_pos.le leak (Real.rpow_nonneg big.pos.le _)
      a.decay.1 smooth' (by positivity) start ((a.L V)%a.r) ((a.L V)/a.r)
      (Nat.mod_add_div _ _).le y
    rw [Nat.mod_add_div] at r
    exact r.trans (a.vanish big.one _ (Nat.le_ceil _) gp gu)
  exact (g.full_bound (Shape.tail (a.L V)) fc a.U_pos.le cap a.r x).trans
    (mul_le_mul_of_nonneg_left (smooth' _ le_rfl x) (amp_nn _ _))
end System

open Tab
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace System
variable (g : System V E)
theorem weighted_overlap (a : Parameters) (sp : g.Spreading a.B a.σ a.τ a.r)
    (h : a.ready (nV V)) {E₀ : ℝ} (pos : 0 < E₀)
    (mass : g.Enough a.r (a.L V) E₀) :
    ExpMoment a E₀ (a.eta E₀) (2*amp a.U a.r+1) g := by
  intro x hx T ht ok
  have gp := mul_nonneg (a.eta_ok pos).1.le (Real.sqrt_nonneg (nV V))
  refine (g.pruning gp mass hx T).trans ?_
  have e := g.weighted_bound a sp h pos (T:=T) ht ok x
  linarith only [e,Real.rpow_nonneg h.1.pos.le (-a.Δ/2)]
end System

open System
def MassTarget : Prop :=
  ∀ a : Parameters, ∃ (N : ℕ) (E₀ : ℝ), 0 < E₀ ∧
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (g : System V E),
      N ≤ Fintype.card V → g.Spreading a.B a.σ a.τ a.r → Coverage a E₀ g

theorem repair_iff_mass : RepairTreeTarget ↔ MassTarget := by
  rw [repair_iff_good]
  constructor
  · intro h a
    obtain ⟨N,t,_,_,pos,_,_,H⟩ := h a
    refine ⟨N,t,pos,?_⟩
    intro V E _ _ _ g n sp
    exact (H V E g n sp).1
  intro h a
  obtain ⟨N,t,pos,H⟩ := h a
  obtain ⟨N',big⟩ := a.threshold
  refine ⟨max N N',t,a.eta t,2*amp a.U a.r+1,pos,(a.eta_ok pos).1,
    by linarith [amp_nn a.U a.r],?_⟩
  intro V E _ _ _ g hn sp
  obtain ⟨l,r⟩ := max_le_iff.mp hn
  have mass := H V E g l sp
  exact ⟨mass,g.weighted_overlap a sp (big _ r) pos mass⟩

end
end Green27.Repair
#print axioms Green27.Repair.System.weighted_bound
#print axioms Green27.Repair.System.weighted_overlap
#print axioms Green27.Repair.repair_iff_mass

end

/- 94. Green27.RepairMass -/
section

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe 
open scoped Classical ComplexConjugate
noncomputable section
open Tab
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace System
variable (g : System V E)
theorem collide_tree {d : ℝ} (p : 0 ≤ d) (h : ∀ x y, g.matrix x y ≤ d)
    (N l : ℕ) (pos : 0 < l) (k : ℕ) (x) {S : Finset V}
    (cap : S.card+(Shape.plan k l).tips ≤ N) :
    (g.policy k l x).E (bad S) ≤ (3:ℝ)^k*l*(N*d) := by
  induction k generalizing x S with
  | zero =>
    rw [Shape.plan,Shape.full,Shape.tips_steps,Shape.tail_steps] at cap
    cases l with
    | zero => omega
    | succ l =>
      rw [pow_zero,one_mul,Nat.cast_succ]
      exact g.collide_tail p h N l x cap
  | succ k ih =>
    let a := Shape.plan k l
    let C := (3:ℝ)^k*l*(N*d)
    have cp : 0 ≤ C := by unfold C;positivity
    have eq : Shape.plan (k+1) l = Shape.node a a a := by rw [Shape.plan,Shape.full]; rfl
    rw [policy,eq,node_mean]
    rw [eq,Shape.tips] at cap
    rw [pow_succ,show (3:ℝ)^k*3*l*(N*d)=C+C+C by unfold C;ring]
    refine le_trans ?_ (const_le (g.draw x) (by positivity))
    apply Law.mono
    intro e
    let pt := g.sample a (g.y x e)
    let pj := g.sample a (g.u x e)
    let pw := g.sample a (g.v x e)
    have m : pt.E (bad S) ≤ C := ih (g.y x e) (S:=S) (by change S.card+a.tips ≤ N;omega)
    refine le_trans ?_ (add_le_add (add_le_add m (const_le pt cp)) (const_le pt cp))
    rw [← Law.add,← Law.add]
    apply (g.support a _).le
    intro t ht
    have t1 := Shape.bound a ht
    have m1 : pj.E (bad (t.sup ∪ S)) ≤ C := ih (g.u x e) (S:=t.sup ∪ S) (by
      change _ + a.tips ≤ N; have := card_union_le t.sup S; omega)
    refine le_trans ?_ (add_le_add (add_le_add (const_le pj (bad_nn _ _)) m1) (const_le pj cp))
    rw [← Law.add,← Law.add]
    apply (g.support a _).le
    intro j hj
    have t2 := Shape.bound a hj
    have m2 : pw.E (bad (j.sup ∪ (t.sup ∪ S))) ≤ C := ih (g.v x e)
      (S:=j.sup ∪ (t.sup ∪ S)) (by
        change _ + a.tips ≤ N
        have := card_union_le t.sup S
        have := card_union_le j.sup (t.sup ∪ S)
        omega)
    refine le_trans ?_ (add_le_add (const_le pw (add_nonneg (bad_nn _ _) (bad_nn _ _))) m2)
    rw [← Law.add]
    exact pw.mono (bad_add S x e t j)
end System

open System
namespace Parameters
variable (a : Parameters)

theorem collision_small (h : a.ready (nV V)) :
    (3:ℝ)^a.r*a.L V*(a.size V*(a.B*nV V^(-1/2+a.τ))) ≤ 1/8 := by
  have s := h.1
  have sz := a.sz h
  have b : At (nV V) a.B a.inc := ⟨by linarith [a.bp],by linarith [h.2.1]⟩
  have c := sz.mul (sz.mul (b.mul (s.power (-1/2+a.τ)) s) s) s
  have two := s.const (x:=2) (by norm_num) le_rfl
  have big := ((((c.mul two s).mul two s).mul two s).up s
    (b:=0) (by unfold inc Δ; linarith [a.hs,a.gap])).2
  rw [Real.rpow_zero] at big
  have l : (3:ℝ)^a.r*a.L V ≤ a.size V := by
    unfold size; push_cast
    exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (a.L V) (α:=ℝ)]) (by positivity)
  have z := a.hb
  have m := s.pos
  refine (mul_le_mul_of_nonneg_right l (by positivity)).trans ?_
  linarith only [big]
end Parameters

open Tab
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace System
variable (g : System V E)
theorem good_mass (a : Parameters) (sp : g.Spreading a.B a.σ a.τ a.r)
    (h : a.ready (nV V)) (hp : 2 ≤ a.bet (nV V)) (hp' : 4 ≤ nV V) :
    Coverage a a.cutoff g := by
  intro x hx
  let p := g.policy a.r (a.L V) x
  have raw : 3/4 ≤ p.mass := (mem_filter.mp hx).2
  have pos : 0 < a.L V := Nat.ceil_pos.mpr (mul_pos a.pos (Real.log_pos (by linarith)))
  have bp := a.hb
  have m := h.1.pos
  have c : p.E (bad ∅) ≤ 1/8 :=
    (g.collide_tree (by positivity) sp.entry (a.size V) (a.L V) pos a.r x
      (S:=∅) (by simp [Shape.count,Parameters.size])).trans (a.collision_small h)
  have f := g.sparse_loss a sp h hp hp' x
  have e : p.mass ≤ massOf p (g.good a.cutoff) + p.E (bad ∅) +
      massOf p (fun t => ¬g.SparseLeaves a.cutoff t.sup) := by
    unfold massOf Law.mass
    rw [← Law.add,← Law.add]
    apply Law.mono
    intro t
    by_cases r : t.clean <;> by_cases s : g.SparseLeaves a.cutoff t.sup <;>
      norm_num [good,keep,bad,r,s]
  change massOf p _ ≤ _ at f
  change 1/2 ≤ massOf p _
  linarith only [raw,c,f,e]
end System

theorem mass_proof : MassTarget := by
  intro a
  obtain ⟨n,H⟩ := a.threshold
  obtain ⟨k,K⟩ := large_for a.tiny_pos 1
  refine ⟨max (max n k) 4,a.cutoff,a.cutoff_pos,?_⟩
  intro V E _ _ _ g hn sp
  obtain ⟨t,f⟩ := max_le_iff.mp hn
  obtain ⟨l,r⟩ := max_le_iff.mp t
  exact g.good_mass a sp (H _ l) (K _ r).1.step (by unfold nV;exact_mod_cast f)

theorem repair_tree : RepairTreeTarget := repair_iff_mass.mpr mass_proof

end
end Green27.Repair
#print axioms Green27.Repair.System.collide_tree
#print axioms Green27.Repair.Parameters.collision_small
#print axioms Green27.Repair.System.good_mass
#print axioms Green27.Repair.mass_proof
#print axioms Green27.Repair.repair_tree

end
