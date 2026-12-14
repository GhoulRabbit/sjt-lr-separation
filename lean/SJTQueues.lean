import SJTQueries

/-!
# A queue of conditions

The live positions of a frontier F are 0 through F.last, inclusive.
After removing the head, the remaining positions decrease by one.
The new children occupy the final segment starting at F.last.
-/
namespace SJT
open Function Finset
open scoped Classical ENNReal

structure Frontier where
  last : ℕ
  node : ℕ → Condition

def root : Frontier := ⟨0, fun _ => ⟨[],1,zero_lt_one⟩⟩

def parent (L i : ℕ) := if i < L then i+1 else 0

theorem parent_le (L i : ℕ) : parent L i ≤ L := by unfold parent; split <;> omega

structure Sheet where
  colors : Bool → Finset Word
  lists : ℕ → Finset ℕ

structure Step (G : Program) (g : ℕ → ℕ) (s : ℕ) (F T : Frontier) (H : Sheet) : Prop where
  growth : F.last < T.last
  improves (i) : i ≤ T.last → T.node i ≤ F.node (parent F.last i)
  proper (i) : F.last ≤ i → i ≤ T.last →
    (F.node 0).stem.length < (T.node i).stem.length
  apart (i j) : F.last ≤ i → i ≤ T.last → F.last ≤ j → j ≤ T.last →
    ∀ w : Word, (T.node i).stem <+: w → (T.node j).stem <+: w → i = j
  marked (b w) : w ∈ H.colors b → (F.node 0).stem.length < w.length ∧
    ∃ i, F.last ≤ i ∧ i ≤ T.last ∧ w <+: (T.node i).stem
  nonempty (b) : (H.colors b).Nonempty
  incompatible (b b' w w') : w ∈ H.colors b → w' ∈ H.colors b' →
    ∀ u : Word, w <+: u → w' <+: u → w = w' ∧ b = b'
  weight (b) : (s:ℚ)+2 ≤ ∑ w ∈ H.colors b, (1:ℚ) / 2^(widthOf w)
  small (b) : fair widthOf (miss widthOf (H.colors b)) ≤ (2:ℝ≥0∞)⁻¹ ^ (s+2)
  short (e) : M F.last ≤ g e → g e < M T.last → (H.lists e).card ≤ g e
  covers (k : ℕ) (x : Fin (k+1) → Stream) (a : Fin (k+1) → ℕ) :
    (∀ i, a i ≤ T.last) → (∀ i, Realizes (x i) (T.node (a i))) →
    Injective (fun i => parent F.last (a i)) →
    ∀ e, M F.last ≤ g e → g e < M T.last → ∀ v, G.outputs x e v → v ∈ H.lists e

variable {L : ℕ} {α : Type} [Fintype α] [Nonempty α]

noncomputable def address (α : Type) [Fintype α] [Nonempty α] (L i : ℕ) : α :=
  if h : i-L < Fintype.card α then (Fintype.equivFin α).symm ⟨i-L,h⟩ else Classical.arbitrary α

noncomputable def appendQueue (p : Fin L → Condition) (leaf : α → Condition) : Frontier :=
  ⟨L + Fintype.card α - 1, fun i => if h : i < L then p ⟨i,h⟩ else leaf (address α L i)⟩

theorem append_node (p : Fin L → Condition) (leaf : α → Condition) (i) (h : L ≤ i) :
    (appendQueue p leaf).node i = leaf (address α L i) :=
  dif_neg (not_lt.mpr h)

theorem address_exists (p : Fin L → Condition) (leaf : α → Condition) (a : α) :
    ∃ i, L ≤ i ∧ i ≤ (appendQueue p leaf).last ∧ (appendQueue p leaf).node i = leaf a := by
  let j := Fintype.equivFin α a
  have lt : j.val < Fintype.card α := j.isLt
  refine ⟨L+j.val, by omega, ?_, ?_⟩
  · change L+j.val ≤ L + Fintype.card α - 1
    omega
  · rw [append_node _ _ _ (by omega)]
    simp [address, j]

theorem address_injective (p : Fin L → Condition) (leaf : α → Condition) (i j)
    (li : L ≤ i) (hi : i ≤ (appendQueue p leaf).last)
    (lj : L ≤ j) (hj : j ≤ (appendQueue p leaf).last)
    (h : address α L i = address α L j) : i = j := by
  change i ≤ L + Fintype.card α - 1 at hi
  change j ≤ L + Fintype.card α - 1 at hj
  have lt : 0 < Fintype.card α := Fintype.card_pos
  rw [address, dif_pos (by omega), address, dif_pos (by omega)] at h
  have eq : i - L = j - L := congrArg Fin.val ((Fintype.equivFin α).symm.injective h)
  omega

/-- The position at the head is represented by a *single* new
child even if the old tuple omits the head entirely. -/
theorem lift_tuple {k : ℕ} (p : Fin L → Condition) (leaf : α → Condition)
    (a : Fin (k+1) → ℕ) (inj : Injective (fun i => parent L (a i))) :
    ∃ z : α, ∃ f : Fin (k+1) ↪ Fin (L+1),
      ∀ i, slot (leaf z) p (f i) = (appendQueue p leaf).node (a i) := by
  let f : Fin (k+1) ↪ Fin (L+1) :=
    ⟨fun i => ⟨parent L (a i), Nat.lt_succ_of_le (parent_le L _)⟩,
      fun _ _ e => inj (congrArg Fin.val e)⟩
  obtain ⟨z,hz⟩ : ∃ z : α, ∀ i, L ≤ a i → z = address α L (a i) := by
    by_cases h : ∃ i, L ≤ a i
    · obtain ⟨i,hi⟩ := h
      refine ⟨address α L (a i), ?_⟩
      intro j hj
      have eq : i = j := inj (by simp [parent, not_lt.mpr hi, not_lt.mpr hj])
      rw [eq]
    · exact ⟨Classical.arbitrary _, fun i hi => (h ⟨i,hi⟩).elim⟩
  refine ⟨z,f,fun i => ?_⟩
  by_cases h : a i < L
  · have he : f i = (⟨a i,h⟩ : Fin L).succ := Fin.ext (if_pos h)
    rw [he, slot_succ]
    simp [appendQueue,h]
  · have he : f i = 0 := Fin.ext (if_neg h)
    rw [he, slot_zero, append_node _ _ _ (le_of_not_gt h), hz i (le_of_not_gt h)]

end SJT

#print axioms SJT.parent_le
#print axioms SJT.append_node
#print axioms SJT.address_exists
#print axioms SJT.address_injective
#print axioms SJT.lift_tuple
