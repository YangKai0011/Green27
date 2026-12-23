import Green27.WalkSize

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
