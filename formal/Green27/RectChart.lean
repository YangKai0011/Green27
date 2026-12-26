import Green27.RectPaper

namespace Green27.Repair
open Finset Green27.Sparse Green27.Sparse.Observe System Tab
open scoped Classical ComplexConjugate
noncomputable section
namespace Rectangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
namespace Paper
open Green27.Sparse.Field
variable {n D : ℕ} {G : Type} [AddCommGroup G] [DecidableEq G] (d : Chart G)
theorem chart_sizes (s : Scale n) (degree : (D:ℝ) ≤ (n:ℝ)^(0.026:ℝ))
    (size : (d.C.card:ℝ) ≤ (n:ℝ)^alphabetExp)
    (many : (n:ℝ)^(0.85:ℝ) < (d.E.card:ℝ)) :
    8*D^2*d.C.card ≤ d.E.card ∧ 5*(D:ℝ)^4 < (n:ℝ)^(0.25:ℝ) := by
  have f := s.const (by norm_num : (0:ℝ) ≤ 5) (by norm_num)
  have e := s.const (by norm_num : (0:ℝ) ≤ 8) (by norm_num)
  have r : Cost n D 0.026 := ⟨by positivity,degree⟩
  have m : Cost n d.C.card alphabetExp := ⟨by positivity,size⟩
  have a := (((e.prod (r.times 2 s) s).prod m s).up s (b:=0.85)
    (by norm_num [gap,alphabetExp])).2.trans many.le
  refine ⟨by exact_mod_cast a,?_⟩
  exact (f.prod (r.times 4 s) s).2.trans_lt
    (Real.rpow_lt_rpow_of_exponent_lt s.lt (by norm_num [gap]))

theorem cover (s : Scale n) (degree : (D:ℝ) ≤ (n:ℝ)^(0.026:ℝ))
    (size : (d.C.card:ℝ) ≤ (n:ℝ)^alphabetExp)
    (many : (n:ℝ)^(0.85:ℝ) < (d.E.card:ℝ))
    (bd : ∀ x, (d.N x).card ≤ D) (sp : d.Split)
    (t : Turn G) (sm : ∀ x ∈ d.F, |t.f x| < 1/4) : d.Covers :=
  fun h => d.high_cover bd (chart_sizes d s degree size many).1 (d.crossing sp t sm) h

theorem incident (s : Scale n) (degree : (D:ℝ) ≤ (n:ℝ)^(0.026:ℝ))
    (size : (d.C.card:ℝ) ≤ (n:ℝ)^alphabetExp)
    (many : (n:ℝ)^(0.85:ℝ) < (d.E.card:ℝ))
    (bd : ∀ x, (d.N x).card ≤ D) (sp : d.Split) (X : Finset G)
    (large : (n:ℝ)^(0.25:ℝ) < X.card)
    (rich : ∀ x ∈ X, ¬d.High x ∧ ¬d.Paid x ∧ (n:ℝ)^(0.25:ℝ) ≤ (d.nb x).card)
    (t : Turn G) (τ : ℝ) (hp : 0 < τ) (test : d.Test t (9*τ)) :
    ∀ h ∈ d.incident, |t.f h| ≤ 100*τ := by
  obtain ⟨m,k⟩ := chart_sizes d s degree size many
  have l : 5*D^4 < X.card := by exact_mod_cast k.trans large
  have g (x) (hx : x ∈ X) : ¬d.High x ∧ ¬d.Paid x ∧ 2*D^4 < (d.nb x).card := by
    obtain ⟨u,v,r⟩ := rich x hx
    refine ⟨u,v,?_⟩
    exact_mod_cast (show (2:ℝ)*(D:ℝ)^4 < (d.nb x).card by linarith [show 0 ≤ (D:ℝ)^4 by positivity])
  intro h hh
  exact (d.sharp_high_phase_bound bd sp m l g test h hh).trans (by linarith)
end Paper
end Rectangle
end
end Green27.Repair
#print axioms Green27.Repair.Rectangle.Paper.cover
#print axioms Green27.Repair.Rectangle.Paper.incident
