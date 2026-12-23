import Green27.ObservePhase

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
