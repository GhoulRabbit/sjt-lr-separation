import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Independent blocks of fair bits

An index corresponds to an entire finite record prefix. Distinct
indices receive disjoint blocks, even for equal final records.
-/

namespace SJT
open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable def coin : Measure Bool :=
  (2:ℝ≥0∞)⁻¹ • Measure.dirac false + (2:ℝ≥0∞)⁻¹ • Measure.dirac true

instance fair_coin : IsProbabilityMeasure coin := by
  constructor
  simp [coin, Measure.add_apply, Measure.smul_apply, ENNReal.inv_two_add_inv_two]

theorem coin_zero : coin {false} = (2:ℝ≥0∞)⁻¹ := by
  simp [coin, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply]

abbrev Bits (n : ℕ) := Fin n → Bool

def zeros (n : ℕ) : Bits n := fun _ => false

noncomputable def block (n : ℕ) : Measure (Bits n) :=
  Measure.pi (fun _ : Fin n => coin)

instance fair_block (n) : IsProbabilityMeasure (block n) := by
  unfold block
  infer_instance

theorem block_zero (n : ℕ) : (block n) {zeros n} = (2:ℝ≥0∞)⁻¹ ^ n := by
  have eq : ({zeros n} : Set (Bits n)) = univ.pi (fun _ : Fin n => ({false} : Set Bool)) := by
    ext x
    simp only [mem_singleton_iff, mem_pi, mem_univ, true_implies]
    exact ⟨fun h i => congrFun h i, fun h => funext h⟩
  rw [eq, block, Measure.pi_pi]
  simp [coin_zero]

variable {I : Type}
abbrev Tape (d : I → ℕ) := (i : I) → Bits (d i)

noncomputable def fair (d : I → ℕ) : Measure (Tape d) :=
  Measure.infinitePi (fun i => block (d i))

def hit (d : I → ℕ) (i : I) : Set (Tape d) := {x | x i = zeros (d i)}
def miss (d : I → ℕ) (B : Finset I) : Set (Tape d) :=
  {x | ∀ i ∈ B, x i ≠ zeros (d i)}

theorem hit_measurable (d : I → ℕ) (i : I) : MeasurableSet (hit d i) :=
  (measurable_pi_apply i) (measurableSet_singleton _)

theorem hit_size (d : I → ℕ) (i : I) : fair d (hit d i) = (2:ℝ≥0∞)⁻¹ ^ d i := by
  let t (i) : Set (Bits (d i)) := {zeros (d i)}
  have he : hit d i = (↑({i} : Finset I) : Set I).pi t := by
    ext x
    simp [hit, t, Set.mem_pi]
  rw [he, fair, Measure.infinitePi_pi _ (fun j _ => measurableSet_singleton _)]
  simp [t, block_zero]

theorem miss_size (d : I → ℕ) (B : Finset I) :
    fair d (miss d B) = ∏ i ∈ B, (1 - (2:ℝ≥0∞)⁻¹ ^ d i) := by
  let t (i) : Set (Bits (d i)) := {zeros (d i)}ᶜ
  have he : miss d B = (B : Set I).pi t := by
    ext x
    simp [miss, t, Set.mem_pi]
  rw [he, fair, Measure.infinitePi_pi _ (fun j _ => (measurableSet_singleton _).compl)]
  exact Finset.prod_congr rfl fun i _ => by
    rw [prob_compl_eq_one_sub (measurableSet_singleton _), block_zero]

end SJT

#print axioms SJT.coin_zero
#print axioms SJT.block_zero
#print axioms SJT.hit_measurable
#print axioms SJT.hit_size
#print axioms SJT.miss_size
