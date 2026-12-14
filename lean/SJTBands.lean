import SJTExpansion
import Mathlib.Tactic.FieldSimp

/-!
# A single bound for every ordered tuple and the order of choices

J indexes all old tuples. Its cardinal replaces M(L). No upper cutoff
for the queries is needed to choose the number n of steps. The theorem
quantifies over the finite index set **after** choosing r, n and m.
-/
namespace SJT
open Finset
open scoped Classical

variable {P V J : Type} [Preorder P] [Fintype J] {n r m : ℕ}

def Escapes (g : ℕ → ℕ) : Prop := ∀ d, ∃ b, ∀ e ≥ b, d ≤ g e

abbrev Query (I : Finset ℕ) (J : Type) := ↥I × J

noncomputable def tightSet (I : Finset ℕ) (J : Type) [Fintype J] (r : ℕ)
    (g : ℕ → ℕ) : Finset (Query I J) :=
  univ.filter fun q => g q.1.val < (2*r+1) * Fintype.card J

theorem tight_card (g : ℕ → ℕ) (I : Finset ℕ) (J : Type) [Fintype J] (r b : ℕ)
    (hb : ∀ e ≥ b, (2*r+1) * Fintype.card J ≤ g e) :
    (tightSet I J r g).card ≤ b * Fintype.card J := by
  let f : Query I J → ℕ × J := fun q => (q.1.val, q.2)
  have h : (tightSet I J r g).card ≤ ((range b) ×ˢ (univ : Finset J)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro q hq
      have lt := (mem_filter.mp hq).2
      have hl : q.1.val < b := lt_of_not_ge (fun he => (not_le.mpr lt) (hb _ he))
      exact mem_product.mpr ⟨mem_range.mpr hl, mem_univ _⟩
    · intro a _ c _ e
      exact Prod.ext (Subtype.ext (Prod.mk.inj e).1) (Prod.mk.inj e).2
  simpa only [card_product, card_range, card_univ] using h

noncomputable def lists {I : Finset ℕ} (E : Expansion (Query I J) V n r)
    (e : ↥I) := univ.biUnion fun j => E.trace (e,j)

variable {g : ℕ → ℕ} {I : Finset ℕ} {x : Condition} {p : P}
    {F : Machine P (Query I J) V} {E : Expansion (Query I J) V n r}

theorem width (h : Correct F x p m (tightSet I J r g) E)
    (e : ↥I) (he : Fintype.card J ≤ g e.val) : (lists E e).card ≤ g e.val := by
  let c := if g e.val < (2*r+1) * Fintype.card J then 1 else 2*r+1
  have b : ∀ j ∈ (univ : Finset J), (E.trace (e,j)).card ≤ c := by
    intro j _
    simpa [tightSet, c] using h.short (e,j)
  refine (union_bound _ _ _ b).trans ?_
  rw [card_univ]
  unfold c
  split
  · simpa only [Nat.mul_one] using he
  next hf => rw [Nat.mul_comm]; exact le_of_not_gt hf

theorem list_covers (h : Correct F x p m (tightSet I J r g) E)
    (z) (hz : z ∈ E.ids) (y) (hy : y ≤ E.leaf z) (u) (hu : u ≤ p)
    (e : ↥I) (j : J) (v) (e₀ : F.ask y.stem u (e, j) = some v) : v ∈ lists E e :=
  mem_biUnion.mpr ⟨j, mem_univ _, h.covers z hz y hy u hu _ v e₀⟩

theorem split_dyadic (a d : ℕ) :
    1/(2:ℚ)^a = ((2^d : ℕ) : ℚ) * (2 * fee (a+d)) := by
  rw [fee, Nat.cast_pow, Nat.cast_ofNat, pow_succ, pow_add]
  have p : (2:ℚ)^a ≠ 0 := pow_ne_zero _ two_ne_zero
  have q : (2:ℚ)^d ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp
  ring

theorem mass_choice (a s : ℕ) :
    (((s+2)*4*2^a : ℕ) : ℚ) * (1/(2:ℚ)^a) / 4 = (s:ℚ)+2 := by
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_pow]
  have p : (2:ℚ)^a ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp

/-- A uniform choice of parameters works for every subsequent finite
list of indices satisfying the lower cutoff. -/
theorem uniform_band (P V J : Type) [Preorder P] [Fintype J] (x : Condition) (p : P)
    (g : ℕ → ℕ) (hg : Escapes g) (a s : ℕ) (hb : x.budget = 1/(2:ℚ)^a) :
    ∃ (r n m : ℕ), 0 < r ∧ 0 < n ∧ (∃ d : ℕ, n = 2^d) ∧
      ∀ I : Finset ℕ, (∀ e ∈ I, Fintype.card J ≤ g e) →
      ∀ F : Machine P (Query I J) V,
      ∃ t ≤ p, ∃ E : Expansion (Query I J) V n r,
        Correct F x t m (tightSet I J r g) E ∧
        (∀ b, (s:ℚ)+2 ≤ (E.colors b).card * fee m) ∧
        (∀ e : ↥I, (lists E e).card ≤ g e.val) := by
  let r := (s+2)*4*2^a
  obtain ⟨u, hu⟩ := hg ((2*r+1) * Fintype.card J)
  let d := 2 * (u * Fintype.card J)
  have hr : 0 < r := Nat.mul_pos (Nat.mul_pos (by omega) (by decide)) (Nat.pow_pos (by decide))
  have hn : 0 < 2^d := Nat.pow_pos (by decide)
  refine ⟨r, 2^d, a+d, hr, hn, ⟨d, rfl⟩, ?_⟩
  intro I hI F
  have ht : 2 * (tightSet I J r g).card ≤ 2^d :=
    (Nat.mul_le_mul_left 2 (tight_card g I J r u hu)).trans
      (Nat.le_of_lt (Nat.lt_two_pow_self (n := d)))
  obtain ⟨t, ht', E, hE⟩ := bounded_expansion F x p _ _ _ _ hn ht (hb.trans (split_dyadic a d))
  refine ⟨t, ht', E, hE, ?_, fun e => width hE e (hI e.val e.property)⟩
  intro b
  have w := hE.mass b
  rw [hb] at w
  exact (mass_choice a s).symm.le.trans w

end SJT

#print axioms SJT.tight_card
#print axioms SJT.width
#print axioms SJT.list_covers
#print axioms SJT.split_dyadic
#print axioms SJT.mass_choice
#print axioms SJT.uniform_band
