import SJTProfiles
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.List.Infix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring

/-!
# Strict budgets and decisions on finite records

The stored exponent m codes m+1 in the paper. A condition carries a
positive remaining rational allowance. Dyadic refinements are obtained
by retaining unused allowance. We allow arbitrary positive rational
allowances, equivalent at the level of finite strict extensions.

P stands for the other positions in the frontier, ordered by refinement.
A machine sees the designated stem, never its current budget. The only
semantic assumption is persistence of finite positive computations.
-/
namespace SJT
open Finset
open scoped Classical

abbrev Word := List (ℕ × ℕ)

def fee (m : ℕ) : ℚ := 1 / 2^(m+1)

theorem fee_pos (m : ℕ) : 0 < fee m := by
  unfold fee
  exact div_pos zero_lt_one (pow_pos zero_lt_two _)

def cost (s : Word) : ℚ := (s.map fun z => fee z.1).sum

theorem cost_append (s u : Word) : cost (s ++ u) = cost s + cost u := by
  simp [cost]

def marked (s : Word) (m z : ℕ) := s ++ [(m,z)]

@[simp] theorem cost_marked (s : Word) (m z : ℕ) :
    cost (marked s m z) = cost s + fee m := by
  simp [marked, cost_append, cost]

theorem label_unique {s w : Word} {m z z' : ℕ}
    (h : marked s m z <+: w) (h' : marked s m z' <+: w) : z = z' := by
  have e : marked s m z = marked s m z' := by
    have len : (marked s m z).length = (marked s m z').length := by simp [marked]
    exact (List.prefix_iff_eq_take.mp h).trans (by rw [len]; exact (List.prefix_iff_eq_take.mp h').symm)
  simpa using List.append_cancel_left (show s ++ [(m,z)] = s ++ [(m,z')] from e)

structure Condition where
  stem : Word
  budget : ℚ
  pos : 0 < budget

def Condition.cap (x : Condition) := cost x.stem + x.budget

instance : Preorder Condition where
  le x y := y.stem <+: x.stem ∧ x.cap ≤ y.cap
  le_refl _ := ⟨List.prefix_rfl, le_rfl⟩
  le_trans _ _ _ h g := ⟨g.1.trans h.1, h.2.trans g.2⟩

theorem Condition.pref {x y : Condition} (h : y ≤ x) : x.stem <+: y.stem := h.1
theorem Condition.cap_le {x y : Condition} (h : y ≤ x) : y.cap ≤ x.cap := h.2

theorem Condition.strict {x y : Condition} (h : y ≤ x) : cost y.stem < x.cap := by
  exact lt_of_lt_of_le (lt_add_of_pos_right _ y.pos) h.2

theorem Condition.extend_iff (x : Condition) (u : Word) :
    (∃ y ≤ x, y.stem = x.stem ++ u) ↔ cost u < x.budget := by
  constructor
  · rintro ⟨y, hy, he⟩
    have h := Condition.strict hy
    rw [he, cost_append, Condition.cap] at h
    exact (add_lt_add_iff_left _).mp h
  · intro h
    let y : Condition := ⟨x.stem ++ u, x.budget - cost u, sub_pos.mpr h⟩
    refine ⟨y, ⟨List.prefix_append _ _, ?_⟩, rfl⟩
    change cost (x.stem ++ u) + (x.budget - cost u) ≤ cost x.stem + x.budget
    rw [cost_append]
    linarith

def localTrial (s : Word) (m z : ℕ) : Condition :=
  ⟨marked s m z, fee m, fee_pos m⟩

theorem trial_cap {s m z} {y : Condition} (h : y ≤ localTrial s m z) :
    y.cap ≤ cost s + 2 * fee m := by
  have a := Condition.cap_le h
  change y.cap ≤ cost (marked s m z) + fee m at a
  rw [cost_marked] at a
  linarith

structure Machine (P Q V : Type) [Preorder P] where
  ask : Word → P → Q → Option V
  persist (w u : Word) (p t : P) (q : Q) (v : V) :
    w <+: u → t ≤ p → ask w p q = some v → ask u t q = some v

variable {P Q V : Type} [Preorder P]

/-- Divergence is asserted only below the specified condition. -/
def Fixed (F : Machine P Q V) (x : Condition) (p : P) (q : Q) : Prop :=
  ∀ (y : Condition) (t : P), y ≤ x → t ≤ p → F.ask y.stem t q = F.ask x.stem p q

theorem Fixed.strengthen {F : Machine P Q V} {x y : Condition} {p t : P} {q : Q}
    (h : Fixed F x p q) (hy : y ≤ x) (ht : t ≤ p) : Fixed F y t q := by
  intro z u az au
  exact (h z u (az.trans hy) (au.trans ht)).trans (h y t hy ht).symm

/-- A single finite existence question suffices to force one answer. -/
theorem decide_one (F : Machine P Q V) (x : Condition) (p : P) (q : Q) :
    ∃ y ≤ x, ∃ t ≤ p, Fixed F y t q := by
  by_cases h : ∃ y ≤ x, ∃ t ≤ p, ∃ v, F.ask y.stem t q = some v
  · obtain ⟨y, hy, t, ht, v, hv⟩ := h
    refine ⟨y, hy, t, ht, ?_⟩
    intro z u hz hu
    exact (F.persist _ _ _ _ q v (Condition.pref hz) hu hv).trans hv.symm
  · have neg (y) (hy : y ≤ x) (t) (ht : t ≤ p) : F.ask y.stem t q = none := by
      cases he : F.ask y.stem t q with
      | none => rfl
      | some v => exact (h ⟨y, hy, t, ht, v, he⟩).elim
    exact ⟨x, le_rfl, p, le_rfl, fun y t hy ht =>
      (neg y hy t ht).trans (neg x le_rfl p le_rfl).symm⟩

theorem decide_list (F : Machine P Q V) (I : Finset Q) (x : Condition) (p : P) :
    ∃ y ≤ x, ∃ t ≤ p, ∀ q ∈ I, Fixed F y t q := by
  induction I using Finset.induction_on with
  | empty => exact ⟨x, le_rfl, p, le_rfl, by simp⟩
  | @insert q I _ ih =>
    obtain ⟨y, hy, t, ht, hI⟩ := ih
    obtain ⟨z, hz, u, hu, hq⟩ := decide_one F y t q
    refine ⟨z, hz.trans hy, u, hu.trans ht, ?_⟩
    intro a ha
    rcases mem_insert.mp ha with rfl | ha'
    · exact hq
    · exact (hI a ha').strengthen hz hu

end SJT

#print axioms SJT.fee_pos
#print axioms SJT.cost_append
#print axioms SJT.cost_marked
#print axioms SJT.label_unique
#print axioms SJT.Condition.pref
#print axioms SJT.Condition.cap_le
#print axioms SJT.Condition.strict
#print axioms SJT.Condition.extend_iff
#print axioms SJT.trial_cap
#print axioms SJT.Fixed.strengthen
#print axioms SJT.decide_one
#print axioms SJT.decide_list
