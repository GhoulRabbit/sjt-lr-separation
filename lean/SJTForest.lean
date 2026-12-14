import SJTStep

/-!
# Infinite iteration, the queue discipline, and separation

A Forest contains the finite data at each stage. Its hypotheses are
exactly the conclusions of the one-step construction. The first
theorem builds such a sequence, including all the lists and marks.
-/
namespace SJT
open Function Finset
open scoped Classical ENNReal

structure Forest (G : Program) (g : ℕ → ℕ) where
  levels : ℕ → Frontier
  report : ℕ → Sheet
  start : levels 0 = root
  step (s : ℕ) : Step G g s (levels s) (levels (s+1)) (report s)

theorem build_forest (G : Program) (g : ℕ → ℕ) (hg : Escapes g) : Nonempty (Forest G g) := by
  choose next sheet ok using step_exists G g hg
  let F : ℕ → Frontier := Nat.rec root next
  exact ⟨⟨F,fun s => sheet s (F s),rfl,fun s => ok s (F s)⟩⟩

variable {G : Program} {g : ℕ → ℕ}
namespace Forest
variable (A : Forest G g)

def L (s) := (A.levels s).last
def node (s i) := (A.levels s).node i

theorem inc : StrictMono A.L := strictMono_nat_of_lt_succ (fun s => (A.step s).growth)

theorem previous {s i} (hi : i ≤ A.L (s+1)) :
    A.node (s+1) i ≤ A.node s (parent (A.L s) i) := (A.step s).improves i hi

theorem ancestor {s t i} (le : s ≤ t) (hi : i ≤ A.L t) :
    ∃ j ≤ A.L s, A.node t i ≤ A.node s j := by
  induction le generalizing i with
  | refl => exact ⟨i,hi,le_rfl⟩
  | @step t h ih =>
    obtain ⟨j,hj,e⟩ := ih (parent_le (A.L t) i)
    exact ⟨j,hj,(A.previous hi).trans e⟩

theorem reaches_head (s i : ℕ) (hi : i ≤ A.L s) : A.node (s+i) 0 ≤ A.node s i := by
  induction i generalizing s with
  | zero => exact le_rfl
  | succ i ih =>
    have h : i ≤ A.L (s+1) := (Nat.le_of_succ_le hi).trans (A.inc (Nat.lt_succ_self s)).le
    have rel := A.previous h
    rw [parent, if_pos (show i < A.L s from hi)] at rel
    rw [show s + (i+1) = s+1+i by omega]
    exact (ih (s+1) h).trans rel

theorem lengths_persist {s t d} (le : s ≤ t)
    (old : ∀ j ≤ A.L s, d ≤ (A.node s j).stem.length) :
    ∀ i ≤ A.L t, d ≤ (A.node t i).stem.length := by
  intro i hi
  obtain ⟨j,hj,sub⟩ := A.ancestor le hi
  exact (old j hj).trans (Condition.pref sub).length_le

/-- A position still at the old minimal length has not yet come
to the head and must advance by one place at every transition. -/
theorem position {s t d} (le : s ≤ t)
    (old : ∀ j ≤ A.L s, d ≤ (A.node s j).stem.length)
    (i) (hi : i ≤ A.L t) (short : (A.node t i).stem.length ≤ d) :
    i+t ≤ A.L s+s := by
  induction le generalizing i with
  | refl => omega
  | @step t h ih =>
    by_cases lt : i < A.L t
    · have sub := A.previous hi
      rw [parent, if_pos lt] at sub
      have := ih (i+1) lt ((Condition.pref sub).length_le.trans short)
      omega
    · have enough := A.lengths_persist h old 0 (Nat.zero_le _)
      have he : (A.node t 0).stem.length < (A.node (t+1) i).stem.length :=
        (A.step t).proper i (le_of_not_gt lt) hi
      exact False.elim ((not_lt.mpr short) (enough.trans_lt he))

theorem long (d : ℕ) : ∃ s, ∀ t ≥ s, ∀ i ≤ A.L t, d ≤ (A.node t i).stem.length := by
  induction d with
  | zero => exact ⟨0,fun _ _ _ _ => Nat.zero_le _⟩
  | succ d ih =>
    obtain ⟨s,h⟩ := ih
    refine ⟨s + A.L s + 1, ?_⟩
    intro t ht i hi
    by_contra! short
    have := A.position (show s ≤ t by omega) (h s le_rfl) i hi (Nat.le_of_lt_succ short)
    omega

theorem unique (s) (i j) (hi : i ≤ A.L s) (hj : j ≤ A.L s) (w : Word)
    (ui : (A.node s i).stem <+: w) (uj : (A.node s j).stem <+: w) : i = j := by
  induction s generalizing i j with
  | zero =>
    have h : A.L 0 = 0 := by rw [L,A.start]; rfl
    omega
  | succ s ih =>
    have e := ih _ _ (parent_le _ _) (parent_le _ _) ((Condition.pref (A.previous hi)).trans ui)
      ((Condition.pref (A.previous hj)).trans uj)
    by_cases li : i < A.L s
    · rw [parent, if_pos li, parent] at e
      split at e <;> omega
    · have lj : A.L s ≤ j := by
        rw [parent, if_neg li, parent] at e
        split at e <;> omega
      exact (A.step s).apart i j (le_of_not_gt li) hi lj hj w ui uj

end Forest
end SJT

#print axioms SJT.build_forest
#print axioms SJT.Forest.inc
#print axioms SJT.Forest.previous
#print axioms SJT.Forest.ancestor
#print axioms SJT.Forest.reaches_head
#print axioms SJT.Forest.lengths_persist
#print axioms SJT.Forest.position
#print axioms SJT.Forest.long
#print axioms SJT.Forest.unique
