import SJTCounting
import Mathlib.Data.Finset.Option

/-!
# The charging argument for the expansion

A table lists the answer at every step, arm and query. The arm 'none'
continues along the spine. An answer 'none' means divergence. We even
count the continuing value of each intermediate step in the bound.
-/

namespace SJT
open Finset
open scoped Classical

variable {Q V : Type} {n r : ℕ}

abbrev Table (Q V : Type) (n r : ℕ) := Fin n → Arm r → Q → Option V

def Active (t : Table Q V n r) (i : Fin n) (q : Q) : Prop :=
  ∃ v, t i none q = some v

structure Coherent (t : Table Q V n r) : Prop where
  common (i a q) : (∃ v, t i a q = some v) ↔ Active t i q
  later (i j : Fin n) (lt : i < j) (a : Arm r) (q : Q) (v : V) :
    t i none q = some v → t j a q = some v

def Fresh (t : Table Q V n r) (i : Fin n) (q : Q) : Prop :=
  Active t i q ∧ ∀ j < i, ¬ Active t j q

noncomputable def discarded (t : Table Q V n r) (D : Finset Q) : Finset (Fin n) :=
  univ.filter fun i => ∃ q ∈ D, Fresh t i q

noncomputable def good (t : Table Q V n r) (D : Finset Q) : Finset (Fin n) :=
  univ \ discarded t D

theorem fresh_unique {t : Table Q V n r} {i j : Fin n} {q : Q}
    (hi : Fresh t i q) (hj : Fresh t j q) : i = j := by
  exact le_antisymm (le_of_not_gt (fun h => hi.2 j h hj.1))
    (le_of_not_gt (fun h => hj.2 i h hi.1))

theorem discarded_bound (t : Table Q V n r) (D : Finset Q) :
    (discarded t D).card ≤ D.card := by
  let charges (q : Q) := univ.filter (fun i => Fresh t i q)
  have h : ∀ q ∈ D, (charges q).card ≤ 1 := by
    intro q _
    apply card_le_one.mpr
    intro i hi j hj
    exact fresh_unique (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have e : discarded t D = D.biUnion charges := by
    ext
    simp [discarded, charges]
  rw [e]
  simpa only [Nat.mul_one] using union_bound D charges 1 h

theorem good_bound (t : Table Q V n r) (D : Finset Q) (h : 2 * D.card ≤ n) :
    n ≤ 2 * (good t D).card := by
  have hd := discarded_bound t D
  have he := card_sdiff_add_card_eq_card (subset_univ (discarded t D))
  rw [card_fin] at he
  unfold good
  omega

def Kept (t : Table Q V n r) (D : Finset Q) (i : Fin n) (a : Arm r) : Prop :=
  a = none ∨ i ∈ good t D

noncomputable def answers (t : Table Q V n r) (D : Finset Q) (q : Q) : Finset V :=
  eraseNone (((univ : Finset (Fin n × Arm r)).filter
    (fun u => Kept t D u.1 u.2)).image (fun u => t u.1 u.2 q))

theorem mem_answers (t : Table Q V n r) (D : Finset Q) (q : Q) (v : V) :
    v ∈ answers t D q ↔ ∃ i a, Kept t D i a ∧ t i a q = some v := by
  simp [answers, mem_eraseNone, Prod.exists]

/-- If a value survives, it occurs on a surviving arm of the very
first step where the query has any answer. This includes the case
when all side arms at that step were discarded. -/
theorem localize {t : Table Q V n r} (ht : Coherent t) {D : Finset Q} {q : Q}
    (h : (answers t D q).Nonempty) :
    ∃ i, Fresh t i q ∧ ∀ v ∈ answers t D q, ∃ a, Kept t D i a ∧ t i a q = some v := by
  let I := (univ : Finset (Fin n)).filter (fun i => Active t i q)
  have pos : I.Nonempty := by
    obtain ⟨v, hv⟩ := h
    obtain ⟨i, a, _, he⟩ := (mem_answers t D q v).mp hv
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, (ht.common i a q).mp ⟨v, he⟩⟩⟩
  let i := I.min' pos
  have hi : Active t i q := (mem_filter.mp (I.min'_mem pos)).2
  have lo : ∀ j, Active t j q → i ≤ j :=
    fun j hj => I.min'_le j (mem_filter.mpr ⟨mem_univ _, hj⟩)
  refine ⟨i, ⟨hi, fun j lt hj => (not_le.mpr lt) (lo j hj)⟩, ?_⟩
  intro v hv
  obtain ⟨j, a, ha, hj⟩ := (mem_answers t D q v).mp hv
  rcases (lo j ((ht.common j a q).mp ⟨v, hj⟩)).eq_or_lt with he | lt
  · subst j
    exact ⟨a, ha, hj⟩
  · obtain ⟨w, hw⟩ := hi
    have ew : w = v := Option.some.inj ((ht.later i j lt a q w hw).symm.trans hj)
    exact ⟨none, Or.inl rfl, ew ▸ hw⟩

theorem answer_bound {t : Table Q V n r} (ht : Coherent t) (D : Finset Q) (q : Q) :
    (answers t D q).card ≤ if q ∈ D then 1 else 2*r+1 := by
  by_cases h : (answers t D q).Nonempty
  · obtain ⟨i, hi, hh⟩ := localize ht h
    split
    next hq =>
      have bad : i ∈ discarded t D := mem_filter.mpr ⟨mem_univ _, q, hq, hi⟩
      have only (v) (hv : v ∈ answers t D q) : t i none q = some v := by
        obtain ⟨a, ha, e⟩ := hh v hv
        rcases ha with e' | good'
        · exact e' ▸ e
        · exact ((mem_sdiff.mp good').2 bad).elim
      exact card_le_one.mpr (fun _ hv _ hw => Option.some.inj ((only _ hv).symm.trans (only _ hw)))
    next =>
      have sub : (answers t D q).image some ⊆ univ.image (fun a => t i a q) := by
        intro u hu
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
        obtain ⟨a, _, ha⟩ := hh v hv
        exact mem_image.mpr ⟨a, mem_univ _, ha⟩
      have b := (card_le_card sub).trans card_image_le
      rwa [card_image_of_injective _ (fun _ _ h' => Option.some.inj h'), card_univ,
        card_arm] at b
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    exact Nat.zero_le _

/-- There are still at least nr/2 distinct marked exits of either
fixed color. The colors are supplied by the two copies of this set. -/
noncomputable def exits (t : Table Q V n r) (D : Finset Q) :=
  (good t D) ×ˢ (univ : Finset (Fin r))

theorem exit_bound (t : Table Q V n r) (D : Finset Q) (h : 2 * D.card ≤ n) :
    n * r ≤ 2 * (exits t D).card ∧ (exits t D).card ≤ n * r := by
  rw [exits, card_product, card_fin, ← Nat.mul_assoc]
  have hu := card_le_card (subset_univ (good t D))
  rw [card_fin] at hu
  exact ⟨Nat.mul_le_mul_right _ (good_bound t D h), Nat.mul_le_mul_right _ hu⟩

end SJT

#print axioms SJT.fresh_unique
#print axioms SJT.discarded_bound
#print axioms SJT.good_bound
#print axioms SJT.mem_answers
#print axioms SJT.localize
#print axioms SJT.answer_bound
#print axioms SJT.exit_bound
