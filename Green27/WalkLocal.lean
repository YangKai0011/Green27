import Green27.WalkKernel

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
