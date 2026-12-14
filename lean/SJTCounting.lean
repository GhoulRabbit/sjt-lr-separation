import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Order.WellFounded
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Option

/-!
# Choosing equally many alternatives after common refinements

The parameter in these lemmas contains every old condition except the
one being split. Smaller parameters are stronger. The choices at one
position need not be compatible with each other.
-/

namespace SJT
open Finset

theorem union_bound {ι α : Type} [DecidableEq α] (I : Finset ι) (A : ι → Finset α)
    (w : ℕ) (h : ∀ i ∈ I, (A i).card ≤ w) :
    (I.biUnion A).card ≤ I.card * w := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.biUnion_insert, Finset.card_insert_of_not_mem hi, Nat.succ_mul]
    specialize ih fun j hj => h j (mem_insert_of_mem hj)
    have h₁ := h i (mem_insert_self i _)
    have h₂ := Finset.card_union_le (A i) (I.biUnion A)
    omega

/-- Every color class of size less than the desired size would force
the entire set of trials to be too small. -/
theorem one_color {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (p : α → β)
    (h : Fintype.card β * (Fintype.card γ - 1) < Fintype.card α) :
    ∃ (b : β) (f : γ ↪ α), ∀ j, p (f j) = b := by
  classical
  let fiber (b : β) := univ.filter (fun i : α => p i = b)
  have ex : ∃ b, Fintype.card γ ≤ (fiber b).card := by
    by_contra hb
    have bd : ∀ b ∈ (univ : Finset β), (fiber b).card ≤ Fintype.card γ - 1 := by
      intro b _
      have : ¬ Fintype.card γ ≤ (fiber b).card := fun e => hb ⟨b, e⟩
      omega
    have cover : univ.biUnion fiber = univ := by
      ext a
      exact ⟨fun _ => mem_univ _, fun _ => mem_biUnion.mpr
        ⟨p a, mem_univ _, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩⟩
    have z := union_bound _ _ _ bd
    rw [cover, card_univ, card_univ] at z
    exact (Nat.not_le.mpr h) z
  obtain ⟨b, hb⟩ := ex
  obtain ⟨J, hJ, he⟩ := Finset.exists_subset_card_eq hb
  let e : γ ≃ ↥J := Fintype.equivOfCardEq (by simp [he])
  let f : γ ↪ α := ⟨fun j => (e j).val, fun _ _ h => e.injective (Subtype.ext h)⟩
  exact ⟨b, f, fun j => (mem_filter.mp (hJ (e j).property)).2⟩

/-- Decide trials in sequence, including the ones later discarded. -/
theorem sequential {P L X : Type} [Preorder P] (R : L → P → X → Prop)
    (choose : ∀ z p, ∃ p' ≤ p, ∃ x, R z p' x)
    (stable : ∀ z p x p', R z p x → p' ≤ p → R z p' x)
    (I : Finset L) (p : P) :
    ∃ p' ≤ p, ∀ z ∈ I, ∃ x, R z p' x := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨p, le_rfl, by simp⟩
  | @insert z I _ ih =>
    obtain ⟨t, ht, hI⟩ := ih
    obtain ⟨u, hu, hu'⟩ := choose z t
    refine ⟨u, hu.trans ht, ?_⟩
    intro j hj
    rcases mem_insert.mp hj with e | hj'
    · exact e.symm ▸ hu'
    · obtain ⟨x, hx⟩ := hI j hj'
      exact ⟨x, stable j t x u hx hu⟩

/-- The continuing option and r exits of each color. -/
abbrev Arm (r : ℕ) := Option (Bool × Fin r)

theorem card_arm (r : ℕ) : Fintype.card (Arm r) = 2*r+1 := by
  simp [Arm, Fintype.card_prod]

abbrev Label (Q : Type) [Fintype Q] (r : ℕ) :=
  Fin ((2*r) * 2 ^ Fintype.card Q + 1)

/-- Choose all arms with the same profile and a single final parameter.
A profile records *domains*, not values. -/
theorem common_arms {Q P X : Type} [Fintype Q] [Preorder P] (r : ℕ)
    (R : Label Q r → P → X → Prop)
    (choose : ∀ z p, ∃ p' ≤ p, ∃ x, R z p' x)
    (stable : ∀ z p x p', R z p x → p' ≤ p → R z p' x)
    (profile : X → Finset Q) (p : P) :
    ∃ (p' : P) (_ : p' ≤ p) (f : Arm r ↪ Label Q r) (x : Arm r → X),
      (∀ a, R (f a) p' (x a)) ∧ (∀ a, profile (x a) = profile (x none)) := by
  classical
  obtain ⟨p', hp', hall⟩ := sequential R choose stable univ p
  choose y hy using (fun z => hall z (mem_univ z))
  have bd : Fintype.card (Finset Q) * (Fintype.card (Arm r) - 1) <
      Fintype.card (Label Q r) := by
    rw [Fintype.card_finset, card_arm, Fintype.card_fin, Nat.add_sub_cancel, Nat.mul_comm]
    exact Nat.lt_succ_self _
  obtain ⟨_, f, hf⟩ := one_color (fun z => profile (y z)) bd
  exact ⟨p', hp', f, fun a => y (f a), fun a => hy _, fun a => (hf a).trans (hf none).symm⟩

end SJT

#print axioms SJT.union_bound
#print axioms SJT.one_color
#print axioms SJT.sequential
#print axioms SJT.card_arm
#print axioms SJT.common_arms
