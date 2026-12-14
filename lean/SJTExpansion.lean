import SJTLeaves

/-!
# A bounded expansion (the finite mathematical assertion of Lemma 2.2)

The theorem constructs a parameter refinement, an actual set of leaf
addresses, a condition and a mark at each address, the two disjoint
sets of marks, and a table of possible answers. All leaves are
incompatible. The answer table works under every future refinement.
The proof is classical and does not certify an oracle program.
-/

namespace SJT
open Finset
open scoped Classical

variable {Q V P : Type} [Preorder P] {r n m : ℕ}

structure Expansion (Q V : Type) (n r : ℕ) where
  ids : Finset (Address n r)
  leaf : Address n r → Condition
  mark : Address n r → Word
  colors : Bool → Finset Word
  trace : Q → Finset V

/-- The number r is the number of exits of each color per good step.
The exponent m in the code means m+1 in the manuscript. -/
structure Correct (F : Machine P Q V) (x : Condition) (p : P) (m : ℕ)
    (D : Finset Q) (E : Expansion Q V n r) : Prop where
  terminal : none ∈ E.ids
  bound : E.ids.card ≤ 1 + n * (2*r)
  refines (z) : z ∈ E.ids → E.leaf z ≤ x
  marked_leaf (z) : z ∈ E.ids →
    x.stem <+: E.mark z ∧ x.stem.length < (E.mark z).length ∧
    E.mark z <+: (E.leaf z).stem ∧ ∃ u l, E.mark z = marked u m l
  unique (z z' : Address n r) (w : Word) : z ∈ E.ids → z' ∈ E.ids →
    E.mark z <+: w → E.mark z' <+: w → z = z'
  realized (b w) : w ∈ E.colors b → ∃ z ∈ E.ids, z ≠ none ∧ E.mark z = w
  separate (b b' w) : w ∈ E.colors b → w ∈ E.colors b' → b = b'
  mass (b) : r * x.budget / 4 ≤ (E.colors b).card * fee m
  short (q) : (E.trace q).card ≤ if q ∈ D then 1 else 2*r+1
  fixed (z) : z ∈ E.ids → ∀ q, Fixed F (E.leaf z) p q
  covers (z) : z ∈ E.ids → ∀ y ≤ E.leaf z, ∀ t ≤ p, ∀ q v,
    F.ask y.stem t q = some v → v ∈ E.trace q

theorem bounded_expansion [Fintype Q] (F : Machine P Q V) (x : Condition)
    (p : P) (D : Finset Q) (n r m : ℕ) (hn : 0 < n) (tight : 2 * D.card ≤ n)
    (split : x.budget = (n : ℚ) * (2 * fee m)) :
    ∃ t ≤ p, ∃ E : Expansion Q V n r, Correct F x t m D E := by
  obtain ⟨t, ht, f, hf⟩ := make_spine F x.stem p r m n
  let T := results f
  let E : Expansion Q V n r := ⟨keptSet T D, leafAt hn f, markAt hn f m,
    colorMarks hn f m D, answers T D⟩
  refine ⟨t, ht, E, none_mem_insertNone, keptSet_bound T D, ?_, ?_, ?_,
    ?_, ?_, ?_, answer_bound hf.coherent D, ?_, ?_⟩
  · exact fun _ _ => hf.below split.ge _ _
  · exact fun z _ => hf.new_mark hn z
  · exact fun a b w _ _ => hf.incompatible hn a b w
  · intro b w hw
    obtain ⟨a, ha, e⟩ := mem_image.mp hw
    exact ⟨colored b a, colored_mem T D ha b, by simp [colored], e⟩
  · exact fun _ _ w => hf.cross_color hn D w
  · intro b
    rw [split]
    exact hf.color_weight hn D tight b
  · intro z _ q y u hy hu
    have ok := (hf.rows (indexOf hn z)).valid (armOf z)
    exact (ok _ hy u hu q).trans (ok _ le_rfl _ le_rfl q).symm
  · intro z hz y hy u hu q v e
    have ok := (hf.rows (indexOf hn z)).valid (armOf z)
    exact (mem_answers T D q v).mpr ⟨_, _, keptSet_kept T D hn z hz,
      (ok _ hy _ hu q).symm.trans e⟩

/-- In particular, no leaf can still realize a mark assigned to any
other leaf, even when the two marks have the same color. -/
theorem Correct.separated {F : Machine P Q V} {x : Condition} {p : P} {D : Finset Q}
    {E : Expansion Q V n r} (h : Correct F x p m D E)
    {z z'} (hz : z ∈ E.ids) (hz' : z' ∈ E.ids)
    {u : Word} (hu : E.mark z <+: u) (hu' : (E.leaf z').stem <+: u) : z = z' :=
  h.unique z z' u hz hz' hu ((h.marked_leaf z' hz').2.2.1.trans hu')

end SJT

#print axioms SJT.bounded_expansion
#print axioms SJT.Correct.separated
