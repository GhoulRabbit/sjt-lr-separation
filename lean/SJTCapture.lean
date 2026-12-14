import SJTMeasure
import Mathlib.Topology.Baire.Lemmas

/-!
# Baire category and the two families of open tests

The path space X is any Baire space of streams with open record
cylinders. The recurrence hypothesis says that each open set contains
the alternatives of arbitrarily late expansions at arbitrary depths.
The proof here does not assume the existence of a path hitting the
given tape, nor does it encode the effectivity of the two tests.
-/
namespace SJT
open MeasureTheory Set
open scoped ENNReal

abbrev Stream := ℕ → ℕ × ℕ

def initial (a : Stream) : ℕ → Word
  | 0 => []
  | n+1 => marked (initial a n) (a n).1 (a n).2

def atRecord (a : Stream) (n : ℕ) := initial a (n+1)

theorem prefix_cost (a : Stream) (n : ℕ) :
    cost (initial a n) = ∑ i ∈ Finset.range n, fee (a i).1 := by
  induction n with
  | zero => simp [cost, initial]
  | succ n ih => rw [initial, cost_marked, ih, Finset.sum_range_succ]

theorem prefix_sum (a : Stream) (bd : ∀ n, cost (initial a n) ≤ 1) :
    (∑' i, (2:ℝ≥0∞)⁻¹ ^ widthOf (atRecord a i)) ≤ 1 := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  have realbd : (∑ i ∈ Finset.range n, ((fee (a i).1 : ℚ) : ℝ)) ≤ 1 := by
    rw [← Rat.cast_sum, ← prefix_cost]
    exact_mod_cast bd n
  have he (j : ℕ) : ENNReal.ofReal (fee j : ℝ) = (2:ℝ≥0∞)⁻¹ ^ (j+1) := by
    have ew : (fee j : ℝ) = ((2:ℝ)^(j+1))⁻¹ := by simp [fee, one_div]
    rw [ew, ENNReal.ofReal_inv_of_pos (pow_pos zero_lt_two _),
      ENNReal.ofReal_pow (le_of_lt zero_lt_two), ENNReal.ofReal_ofNat, ENNReal.inv_pow]
  have hx := ENNReal.ofReal_le_ofReal realbd
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Rat.cast_nonneg.mpr (fee_pos _).le),
    ENNReal.ofReal_one] at hx
  simpa only [atRecord, initial, width_marked, he] using hx

def pathOpen (a : Stream) (l : ℕ) :=
  manyHits (fun i => hit widthOf (atRecord a i)) l

def treeOpen (A : ℕ → Bool → Finset Word) (l : ℕ) := late (avoid A) l

theorem isOpen_hit {I : Type} (d : I → ℕ) (i : I) : IsOpen (hit d i) :=
  (show Continuous (fun x : Tape d => x i) from continuous_apply i).isOpen_preimage _ (isOpen_discrete ({zeros (d i)} : Set (Bits (d i))))

theorem isOpen_miss {I : Type} (d : I → ℕ) (B : Finset I) : IsOpen (miss d B) := by
  have e : miss d B = ⋂ i ∈ B, (hit d i)ᶜ := by
    ext x
    simp [miss, hit]
  rw [e]
  exact isOpen_biInter_finset fun i _ =>
    (show Continuous (fun x : Tape d => x i) from continuous_apply i).isOpen_preimage _ (isOpen_discrete ({zeros (d i)}ᶜ : Set (Bits (d i))))

theorem path_open_test (a : Stream) (h : ∀ n, cost (initial a n) ≤ 1) (l : ℕ) :
    IsOpen (pathOpen a l) ∧ fair widthOf (pathOpen a l) ≤ (2:ℝ≥0∞)⁻¹ ^ l := by
  refine ⟨?_, path_test widthOf (atRecord a) (prefix_sum a h) l⟩
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨A, card, hx⟩
  refine ⟨⋂ i ∈ A, hit widthOf (atRecord a i), ?_,
    isOpen_biInter_finset (fun _ _ => isOpen_hit _ _), ?_⟩
  · exact fun _ hy => ⟨A, card, fun i hi => mem_iInter.mp (mem_iInter.mp hy i) hi⟩
  · exact mem_iInter.mpr fun i => mem_iInter.mpr fun hi => hx i hi

theorem tree_open_test (A : ℕ → Bool → Finset Word)
    (small : ∀ s b, fair widthOf (avoid A s b) ≤ (2:ℝ≥0∞)⁻¹ ^ (s+2)) (l : ℕ) :
    IsOpen (treeOpen A l) ∧ fair widthOf (treeOpen A l) ≤ (2:ℝ≥0∞)⁻¹ ^ l :=
  ⟨isOpen_iUnion (fun _ => (isOpen_miss _ _).union (isOpen_miss _ _)),
    (two_colors A small l).1⟩

variable {X : Type} [TopologicalSpace X]

def Recurs (a : X → Stream) (A : ℕ → Bool → Finset Word) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → ∀ l n : ℕ, ∃ s ≥ l,
    ∀ w ∈ A s false, ∃ x ∈ U, ∃ i ≥ n, atRecord (a x) i = w

def laterHit (a : X → Stream) (R : Tape widthOf) (n : ℕ) : Set X :=
  {x | ∃ i ≥ n, R ∈ hit widthOf (atRecord (a x) i)}

/-- Outside any one component of the tree test, a dense G-delta
of paths captures the same prescribed tape in all path components. -/
theorem capture [BaireSpace X] (a : X → Stream) (A : ℕ → Bool → Finset Word)
    (openCyl : ∀ i w, IsOpen {x | atRecord (a x) i = w})
    (bd : ∀ x n, cost (initial (a x) n) ≤ 1)
    (recurs : Recurs a A)
    (small : ∀ s b, fair widthOf (avoid A s b) ≤ (2:ℝ≥0∞)⁻¹ ^ (s+2))
    (R : Tape widthOf) (l : ℕ) (pass : R ∉ treeOpen A l) :
    (∀ n, IsOpen (laterHit a R n)) ∧ Dense (⋂ n, laterHit a R n) ∧
    ∀ x ∈ ⋂ n, laterHit a R n, ∀ d, R ∈ pathOpen (a x) d ∧
      IsOpen (pathOpen (a x) d) ∧ fair widthOf (pathOpen (a x) d) ≤ (2:ℝ≥0∞)⁻¹ ^ d := by
  have op (n) : IsOpen (laterHit a R n) := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨i, hi, hx⟩
    refine ⟨{y | atRecord (a y) i = atRecord (a x) i}, ?_, openCyl _ _, rfl⟩
    intro y hy
    refine ⟨i, hi, ?_⟩
    rw [show atRecord (a y) i = _ from hy]
    exact hx
  have dense (n) : Dense (laterHit a R n) := by
    apply dense_iff_inter_open.mpr
    intro U ho hu
    obtain ⟨s, hs, choices⟩ := recurs U ho hu l n
    obtain ⟨w, hw, win⟩ := (two_colors A small l).2 R pass s hs false
    obtain ⟨x, hx, i, hi, e⟩ := choices w hw
    exact ⟨x, hx, i, hi, by rw [e]; exact win⟩
  refine ⟨op, dense_iInter_of_isOpen op dense, ?_⟩
  intro x hx d
  refine ⟨?_, path_open_test _ (bd x) d⟩
  apply infinitely_many (fun i => hit widthOf (atRecord (a x) i)) R _ d
  apply infinite_of_forall_exists_gt
  intro n
  obtain ⟨i, hi, hit'⟩ := mem_iInter.mp hx (n+1)
  exact ⟨i, hit', hi⟩

end SJT

#print axioms SJT.prefix_cost
#print axioms SJT.prefix_sum
#print axioms SJT.isOpen_hit
#print axioms SJT.isOpen_miss
#print axioms SJT.path_open_test
#print axioms SJT.tree_open_test
#print axioms SJT.capture
