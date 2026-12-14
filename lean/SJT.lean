import SJTCode
import SJTGlobal
import SJTOrder

/-!
# A perfect class with shared finite lists and a prescribed-tape property

The theorem is about streams, partial evaluation on words, a countable
family of partial functions, and open tests on a fair product of bits.
All the levels, choices, and tests in this statement are constructed.
Effectivity, the interpretation of the universal oracle program and
the identification with LR and SJT reducibilities are in the paper.
-/
namespace SJT
open MeasureTheory Set Filter Topology Function
open scoped ENNReal Classical Uniformity

def Test (U : ℕ → Set RealTape) : Prop :=
  ∀ d, IsOpen (U d) ∧ fair widthOf (U d) ≤ (2:ℝ≥0∞)⁻¹ ^ d

def Passes (U : ℕ → Set RealTape) (R : RealTape) := ∃ d, R ∉ U d

theorem test_null {U : ℕ → Set RealTape} (test : Test U) :
    fair widthOf (⋂ d, U d) = 0 := by
  refine le_antisymm ?_ bot_le
  apply ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (ENNReal.inv_lt_one.mpr (by norm_num : (1:ℝ≥0∞) < 2)))
  exact Eventually.of_forall fun d => (measure_mono (iInter_subset U d)).trans (test d).2

theorem joint_pass {U : ℕ → Set RealTape} (t : Test U)
    (B : ℕ → ℕ → Set RealTape) (h : ∀ i, Test (B i)) :
    ∃ R, Passes U R ∧ ∀ i, Passes (B i) R := by
  letI : IsProbabilityMeasure (fair widthOf) := by unfold fair; infer_instance
  have zero : fair widthOf ((⋂ d, U d) ∪ ⋃ i, (⋂ d, B i d)) = 0 :=
    measure_union_null (test_null t) (measure_iUnion_null (fun i => test_null (h i)))
  have ne : ((⋂ d, U d) ∪ ⋃ i, (⋂ d, B i d))ᶜ.Nonempty := by
    apply nonempty_compl.mpr
    intro e
    rw [e,measure_univ] at zero
    exact one_ne_zero zero
  obtain ⟨R,hR⟩ := ne
  simpa only [mem_compl_iff,mem_union,mem_iInter,mem_iUnion,not_or,not_forall,
    not_exists, Passes] using (show ∃ R, R ∈ ((⋂ d, U d) ∪ ⋃ i, (⋂ d, B i d))ᶜ from ⟨R,hR⟩)

def Captures (P : Set Stream) (R : RealTape) : Prop :=
  ∃ C : Set P, IsGδ C ∧ Dense C ∧ ∀ x ∈ C, ∀ d, R ∈ pathOpen x.val d

variable {G : Program} {g : ℕ → ℕ}

theorem Forest.dense_capture (A : Forest G g) (R : RealTape)
    (h : Passes (treeOpen A.marks) R) : Captures A.paths R := by
  letI : CompleteSpace A.paths := A.closed.completeSpace_coe
  letI : (𝓤 ↥A.paths).IsCountablyGenerated := by rw [uniformity_subtype]; infer_instance
  letI : BaireSpace A.paths := BaireSpace.of_pseudoEMetricSpace_completeSpace (X := ↥A.paths)
  obtain ⟨d,hd⟩ := h
  obtain ⟨op,den,hits⟩ := capture (fun x : A.paths => x.val) A.marks A.path_cylinders
    (fun x => A.cost_bound x.property) A.recurs A.small R d hd
  exact ⟨_,IsGδ.iInter (fun n => (op n).isGδ),den,fun x hx j => (hits x hx j).1⟩

def Codes (P : Set Stream) (U : ℕ → Set RealTape)
    (f : RealTape → Data → Stream) : Prop :=
  (∀ R, Continuous (f R)) ∧ (∀ R D, f R D ∈ P) ∧
  (∀ R S D E, f R D = f S E → D = E) ∧
  ∀ R, Passes U R → ∀ D d, R ∈ pathOpen (f R D) d

theorem Forest.codes (A : Forest G g) : Codes A.paths (treeOpen A.marks) A.code := by
  refine ⟨A.code_continuous,A.code_mem,fun _ _ _ _ e => A.recover e,?_⟩
  rintro R ⟨l,h⟩ D d
  exact A.code_captured R l h D d

/-- Common lists and both kinds of tests refer to a single class
constructed before any external tape or order is specified. -/
theorem perfect_class (G : Program) (F : PartialFamily) :
    ∃ (g : ℕ → ℕ) (A : Forest G g) (T : ℕ → Finset ℕ),
      OrderBound g ∧
      (∀ h, Listed F h → OrderBound h → ∃ a, ∀ e ≥ a, g e ≤ h e) ∧
      A.paths.Nonempty ∧ IsCompact A.paths ∧ Perfect A.paths ∧
      Common G g A.paths T ∧
      (∀ e s, Assigned (fun t => M (A.L t)) g e s → T e = (A.report s).lists e) ∧
      (∀ x ∈ A.paths, Test (pathOpen x)) ∧ Test (treeOpen A.marks) ∧
      Codes A.paths (treeOpen A.marks) A.code ∧
      (∀ R, Passes (treeOpen A.marks) R → Captures A.paths R) ∧
      ∀ B : ℕ → ℕ → Set RealTape, (∀ i, Test (B i)) →
        ∃ R, (∀ i, Passes (B i) R) ∧ Captures A.paths R := by
  obtain ⟨g,ord,_,slow⟩ := slow_order F
  obtain ⟨A⟩ := build_forest G g ord.2.2
  obtain ⟨T,common,read⟩ := A.common_lists ord.2.2 ord.1
  have test : Test (treeOpen A.marks) := tree_open_test _ A.small
  refine ⟨g,A,T,ord,slow,A.nonempty,A.compact,A.perfect,common,read,
    fun x hx => path_open_test x (A.cost_bound hx),test,A.codes,A.dense_capture,?_⟩
  intro B hB
  obtain ⟨R,h,h'⟩ := joint_pass test B hB
  exact ⟨R,h',A.dense_capture R h⟩

end SJT

#print axioms SJT.test_null
#print axioms SJT.joint_pass
#print axioms SJT.Forest.dense_capture
#print axioms SJT.Forest.codes
#print axioms SJT.perfect_class
