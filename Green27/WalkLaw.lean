import Green27.WalkSign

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
