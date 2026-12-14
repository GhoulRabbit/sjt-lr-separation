import SJTTests
import SJTBands

/-!
# A late miss is rare

The index type for independent blocks is the type of whole record
prefixes. Each expansion has a common block length. The proof uses its
mass bound, then the geometric tail for the union of the two colors.
-/
namespace SJT
open MeasureTheory Set
open scoped ENNReal

theorem exp_decay (p : ℝ) (k l : ℕ) (one : p ≤ 1) (h : (l:ℝ) ≤ (k:ℝ)*p) :
    (1-p)^k ≤ ((2:ℝ)^l)⁻¹ := by
  have le : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    _ ≤ (Real.exp (-p))^k := pow_le_pow_left₀ (sub_nonneg.mpr one)
      (by linarith [Real.add_one_le_exp (-p)]) k
    _ = Real.exp ((k:ℝ) * (-p)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-(l:ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = ((Real.exp 1)^l)⁻¹ := by rw [Real.exp_neg, ← Real.exp_nat_mul, mul_one]
    _ ≤ _ := by
      simpa only [one_div] using one_div_le_one_div_of_le (pow_pos zero_lt_two l)
        (pow_le_pow_left₀ (le_of_lt zero_lt_two) le l)

theorem miss_constant {I : Type} (d : I → ℕ) (B : Finset I) (m l : ℕ)
    (size : ∀ i ∈ B, d i = m+1) (mass : (l:ℚ) ≤ B.card * fee m) :
    fair d (miss d B) ≤ (2:ℝ≥0∞)⁻¹ ^ l := by
  let p : ℝ := (fee m : ℝ)
  have he : p = ((2:ℝ)^(m+1))⁻¹ := by simp [p, fee, one_div]
  have ep : ENNReal.ofReal p = (2:ℝ≥0∞)⁻¹ ^ (m+1) := by
    rw [he, ENNReal.ofReal_inv_of_pos (pow_pos zero_lt_two _),
      ENNReal.ofReal_pow (le_of_lt zero_lt_two), ENNReal.ofReal_ofNat, ENNReal.inv_pow]
  have hp : 0 ≤ p := (Rat.cast_nonneg.mpr (fee_pos m).le)
  have h1 : p ≤ 1 := by
    rw [he]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  have hx : (l:ℝ) ≤ B.card * p := by
    unfold p
    exact_mod_cast mass
  calc
    _ = ∏ _i ∈ B, ENNReal.ofReal (1-p) := by
      rw [miss_size]
      apply Finset.prod_congr rfl
      intro i hi
      rw [size i hi, ENNReal.ofReal_sub 1 hp, ENNReal.ofReal_one, ep]
    _ = ENNReal.ofReal ((1-p)^B.card) := by
      rw [Finset.prod_const, ENNReal.ofReal_pow (sub_nonneg.mpr h1)]
    _ ≤ ENNReal.ofReal (((2:ℝ)^l)⁻¹) := ENNReal.ofReal_le_ofReal (exp_decay _ _ _ h1 hx)
    _ = _ := by
      rw [ENNReal.ofReal_inv_of_pos (pow_pos zero_lt_two _),
        ENNReal.ofReal_pow (le_of_lt zero_lt_two), ENNReal.ofReal_ofNat, ENNReal.inv_pow]

def widthOf (w : Word) : ℕ :=
  match w.reverse with
  | [] => 1
  | (m,_) :: _ => m+1

@[simp] theorem width_marked (u : Word) (m z : ℕ) :
    widthOf (marked u m z) = m+1 := by simp [widthOf, marked]

theorem Correct.miss_bound {Q V P : Type} [Preorder P] {n r m : ℕ}
    {F : Machine P Q V} {x : Condition} {p : P} {D : Finset Q} {E : Expansion Q V n r}
    (h : Correct F x p m D E) (s : ℕ) (mass : (s:ℚ)+2 ≤ r * x.budget / 4) (b : Bool) :
    fair widthOf (miss widthOf (E.colors b)) ≤ (2:ℝ≥0∞)⁻¹ ^ (s+2) := by
  apply miss_constant _ _ m
  · intro w hw
    obtain ⟨z, hz, _, rfl⟩ := h.realized b w hw
    obtain ⟨u, l, e⟩ := (h.marked_leaf z hz).2.2.2
    rw [e, width_marked]
  · simpa only [Nat.cast_add, Nat.cast_ofNat] using mass.trans (h.mass b)

def avoid (A : ℕ → Bool → Finset Word) (s : ℕ) (b : Bool) :=
  miss widthOf (A s b)

/-- A single uniformly bounded sequence of tests. Avoiding one
component gives a hit of each color at every subsequent stage. -/
theorem two_colors (A : ℕ → Bool → Finset Word)
    (small : ∀ s b, fair widthOf (avoid A s b) ≤ (2:ℝ≥0∞)⁻¹ ^ (s+2)) (l : ℕ) :
    fair widthOf (late (avoid A) l) ≤ (2:ℝ≥0∞)⁻¹ ^ l ∧
    ∀ x ∉ late (avoid A) l, ∀ s ≥ l, ∀ b, ∃ w ∈ A s b, x ∈ hit widthOf w := by
  refine ⟨late_test _ _ small l, ?_⟩
  intro x hx s hs b
  apply Classical.byContradiction
  intro h
  exact eventually_both _ _ hx s hs b (fun w hw he => h ⟨w, hw, he⟩)

end SJT

#print axioms SJT.exp_decay
#print axioms SJT.miss_constant
#print axioms SJT.width_marked
#print axioms SJT.Correct.miss_bound
#print axioms SJT.two_colors
