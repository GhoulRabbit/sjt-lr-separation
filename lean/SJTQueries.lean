import SJTRealizations
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Fin

/-!
# All ordered tuples, with no repetition

A queue consists of its head and L other positions. A tuple of arity
k+1 is an embedding into its L+1 positions. A program takes the index
and the finite words in their specified order. It may ignore any of
them. A witness to convergence uses only an initial word in each
coordinate.
-/
namespace SJT
open Function Finset
open scoped Classical

abbrev Tuples (L : ℕ) := Σ i : Fin (L+1), (Fin (i.val+1) ↪ Fin (L+1))

noncomputable def M (L : ℕ) := Fintype.card (Tuples L)

theorem count_tuples (L : ℕ) :
    M L = ∑ i : Fin (L+1), (L+1).descFactorial (i.val+1) := by
  simp only [M, Tuples, Fintype.card_sigma, Fintype.card_embedding_eq, Fintype.card_fin]

theorem one_tuple : M 0 = 1 := by
  rw [count_tuples, Fin.sum_univ_one]
  rfl

theorem more_tuples : StrictMono M := by
  apply strictMono_nat_of_lt_succ
  intro l
  simp only [M, Tuples, Fintype.card_sigma]
  rw [Fin.sum_univ_castSucc (n := l+1)]
  apply lt_of_le_of_lt _ (lt_add_of_pos_right _ _)
  · apply sum_le_sum
    intro i _
    apply Fintype.card_le_of_injective (fun f => f.trans Fin.castSuccEmb)
    intro f g h
    apply Embedding.ext
    intro x
    exact Fin.castSuccEmb.injective (congrArg (fun (a : Fin (i.val+1) ↪ Fin (l+1+1)) => a x) h)
  · exact Fintype.card_pos_iff.mpr ⟨Embedding.refl _⟩

structure Program where
  run (k e : ℕ) : (Fin (k+1) → Word) → Option ℕ
  stable (k e : ℕ) (u v : Fin (k+1) → Word) (z : ℕ) :
    (∀ i, u i <+: v i) → run k e u = some z → run k e v = some z

variable {L k : ℕ} {B : Finset ℕ}

def Program.outputs (G : Program) (x : Fin (k+1) → Stream) (e v : ℕ) : Prop :=
  ∃ j : Fin (k+1) → ℕ, G.run k e (fun i => initial (x i) (j i)) = some v

theorem Program.unique {G : Program} {x : Fin (k+1) → Stream} {e u v : ℕ}
    (a : G.outputs x e u) (b : G.outputs x e v) : u = v := by
  obtain ⟨j, hj⟩ := a
  obtain ⟨t, ht⟩ := b
  let w i := initial (x i) (max (j i) (t i))
  exact Option.some.inj ((G.stable _ _ _ w _ (fun i => initial_mono _ (le_max_left _ _)) hj).symm.trans
    (G.stable _ _ _ w _ (fun i => initial_mono _ (le_max_right _ _)) ht))

def slot {α : Type} (x : α) (p : Fin L → α) : Fin (L+1) → α := Fin.cons x p

@[simp] theorem slot_zero {α : Type} (x : α) (p : Fin L → α) : slot x p 0 = x := rfl

@[simp] theorem slot_succ {α : Type} (x : α) (p : Fin L → α) (j : Fin L) :
    slot x p j.succ = p j := Fin.cons_succ _ _ _

def Program.asQuery (G : Program) (B : Finset ℕ) (L : ℕ) :
    Computation (Fin L) (Query B (Tuples L)) ℕ where
  run w p q := G.run q.2.1.val q.1.val (fun i => slot w p (q.2.2 i))
  stays w u p t q v hw hp := by
    apply G.stable
    have sub (j) : slot w p j <+: slot u t j := by
      cases j using Fin.cases with
      | zero => exact hw
      | succ j => simpa using hp j
    exact fun i => sub _

theorem complete_tuple {α : Type} (f : α ↪ Fin (L+1)) (x : α → Stream)
    (y : Fin (L+1) → Condition) (h : ∀ i, Realizes (x i) (y (f i))) :
    ∃ z : Fin (L+1) → Stream, (∀ j, Realizes (z j) (y j)) ∧ (∀ i, z (f i) = x i) := by
  choose g hg using fun j => inhabited_condition (y j)
  refine ⟨extend f x g, ?_, f.injective.extend_apply x g⟩
  intro j
  by_cases a : ∃ i, f i = j
  · obtain ⟨i,rfl⟩ := a
    rw [f.injective.extend_apply]
    exact h i
  · rw [extend_apply' x g j a]
    exact hg j

/-- A tuple can omit the head, or visit it once at any location. -/
theorem simulated {G : Program} {e : ↥B} {v : ℕ} {x : Fin (k+1) → Stream}
    (hv : G.outputs x e.val v)
    (f : Fin (k+1) ↪ Fin (L+1)) (y : Condition) (p : Fin L → Condition)
    (h : ∀ i, Realizes (x i) (slot y p (f i))) :
    ∃ X Y, ∃ q : Tuples L, Realizes X y ∧ (∀ j, Realizes (Y j) (p j)) ∧
      Halts (G.asQuery B L) X Y (e,q) v := by
  have size : k < L+1 := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ f.injective
  obtain ⟨z,hz,eq⟩ := complete_tuple f x (slot y p) h
  obtain ⟨j,hj⟩ := hv
  let J := extend f j (fun _ => 0)
  refine ⟨z 0, fun i => z i.succ, ⟨⟨k, size⟩, f⟩, hz 0, fun i => ?_, J 0,
    (fun i => J i.succ), ?_⟩
  · simpa using hz i.succ
  let w := slot (initial (z 0) (J 0)) (fun i : Fin L => initial (z i.succ) (J i.succ))
  have he (i : Fin (L+1)) : w i = initial (z i) (J i) := by
    cases i using Fin.cases <;> simp [w]
  change G.run k e.val (fun i => w (f i)) = some v
  have e' : (fun i => w (f i)) = (fun i => initial (x i) (j i)) := by
    funext i
    rw [he, eq, show J (f i) = j i from f.injective.extend_apply _ _ _]
  rwa [e']

end SJT

#print axioms SJT.count_tuples
#print axioms SJT.one_tuple
#print axioms SJT.more_tuples
#print axioms SJT.Program.unique
#print axioms SJT.slot_zero
#print axioms SJT.slot_succ
#print axioms SJT.complete_tuple
#print axioms SJT.simulated
