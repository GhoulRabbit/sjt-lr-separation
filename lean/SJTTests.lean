import SJTBlocks

/-!
# The two probability estimates

The first family of tests uses only finite witnesses to many hits.
The second family covers late failures of either color. No
independence across stages, or even between colors, is assumed.
-/
namespace SJT
open MeasureTheory Set
open scoped ENNReal

variable {Ω I : Type}

def manyHits (E : ℕ → Set Ω) (d : ℕ) : Set Ω :=
  {x | ∃ A : Finset ℕ, A.card = 2^d ∧ ∀ i ∈ A, x ∈ E i}

theorem infinitely_many (E : ℕ → Set Ω) (x : Ω)
    (hx : {i | x ∈ E i}.Infinite) : ∀ d, x ∈ manyHits E d := by
  intro d
  obtain ⟨A, sub, h⟩ := hx.exists_subset_card_eq (2^d)
  exact ⟨A, h, fun _ hi => sub hi⟩

theorem hits_test [MeasurableSpace Ω] (μ : Measure Ω) (E : ℕ → Set Ω)
    (meas : ∀ i, MeasurableSet (E i)) (cost : (∑' i, μ (E i)) ≤ 1) (d : ℕ) :
    μ (manyHits E d) ≤ (2:ℝ≥0∞)⁻¹ ^ d := by
  let f (i : ℕ) : Ω → ℝ≥0∞ := (E i).indicator 1
  have mf (i) : Measurable (f i) := Measurable.indicator measurable_const (meas i)
  have subset : manyHits E d ⊆ {x | (2:ℝ≥0∞)^d ≤ ∑' i, f i x} := by
    rintro x ⟨A, card, ha⟩
    have e : ∑ i ∈ A, f i x = (2:ℝ≥0∞)^d := by
      calc
        _ = ∑ _i ∈ A, (1:ℝ≥0∞) :=
            Finset.sum_congr rfl fun i hi => Set.indicator_of_mem (ha i hi) _
        _ = _ := by simp [card]
    exact e.ge.trans (ENNReal.sum_le_tsum A)
  have cost' : (∫⁻ x, ∑' i, f i x ∂μ) ≤ 1 := by
    rw [lintegral_tsum (fun i => (mf i).aemeasurable)]
    simpa only [f, lintegral_indicator_one (meas _)] using cost
  have markov := meas_ge_le_lintegral_div (μ := μ)
    (Measurable.ennreal_tsum mf).aemeasurable (ε := (2:ℝ≥0∞)^d)
    (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top (by simp))
  refine (measure_mono subset).trans (markov.trans ?_)
  simpa only [one_div, ENNReal.inv_pow] using ENNReal.div_le_div_right cost' ((2:ℝ≥0∞)^d)

theorem path_test (d : I → ℕ) (w : ℕ → I)
    (cost : (∑' i, (2:ℝ≥0∞)⁻¹ ^ d (w i)) ≤ 1) (l : ℕ) :
    fair d (manyHits (fun i => hit d (w i)) l) ≤ (2:ℝ≥0∞)⁻¹ ^ l := by
  apply hits_test _ _ (fun i => hit_measurable d (w i))
  simpa only [hit_size] using cost

def late (B : ℕ → Bool → Set Ω) (l : ℕ) : Set Ω :=
  ⋃ j : ℕ, (B (l+j) false ∪ B (l+j) true)

theorem late_test [MeasurableSpace Ω] (μ : Measure Ω) (B : ℕ → Bool → Set Ω)
    (small : ∀ s b, μ (B s b) ≤ (2:ℝ≥0∞)⁻¹ ^ (s+2)) (l : ℕ) :
    μ (late B l) ≤ (2:ℝ≥0∞)⁻¹ ^ l := by
  unfold late
  apply (measure_iUnion_le _).trans
  calc
    _ ≤ ∑' j : ℕ, (2:ℝ≥0∞)⁻¹ ^ (l+1) * (2:ℝ≥0∞)⁻¹ ^ j := by
      apply ENNReal.tsum_le_tsum
      intro j
      apply (measure_union_le _ _).trans
      apply (add_le_add (small _ _) (small _ _)).trans
      rw [pow_succ, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one,
        ← pow_add, show l+j+1 = l+1+j from by omega]
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
        ENNReal.one_sub_inv_two, inv_inv, pow_succ, mul_assoc,
        ENNReal.inv_mul_cancel two_ne_zero (by simp), mul_one]

theorem eventually_both (B : ℕ → Bool → Set Ω) (x : Ω) {l : ℕ} (hx : x ∉ late B l) :
    ∀ s ≥ l, ∀ b, x ∉ B s b := by
  intro s hs b h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hs
  apply hx
  apply Set.mem_iUnion.mpr
  refine ⟨j, ?_⟩
  cases b
  · exact Or.inl h
  · exact Or.inr h

end SJT

#print axioms SJT.infinitely_many
#print axioms SJT.hits_test
#print axioms SJT.path_test
#print axioms SJT.late_test
#print axioms SJT.eventually_both
