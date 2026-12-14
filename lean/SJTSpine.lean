import SJTRows

/-!
# A finite spine of arbitrary length

Only the first arm's stem passes to the next step. The local cap is
not passed along. The other positions are monotonically strengthened.
-/

namespace SJT

variable {P Q V : Type} [Preorder P] {n r m : ℕ}
variable {F : Machine P Q V} {s : Word} {p : P} {f : Fin n → Row Q V r}

structure Spine (F : Machine P Q V) (s : Word) (p : P) (m : ℕ)
    (f : Fin n → Row Q V r) : Prop where
  rows (i) : Sound F p m (f i)
  start (i) : s <+: (f i).base
  linked (i j) : i < j → (f i).stem <+: (f j).base
  spend (i) : cost (f i).base ≤ cost s + (i.val : ℚ) * (2 * fee m)

/-- Only the continuing stem, without its local cap, is used to
construct the rest of the spine. -/
theorem make_spine [Fintype Q] (F : Machine P Q V) (s : Word) (p : P) (r m n : ℕ) :
    ∃ t ≤ p, ∃ f : Fin n → Row Q V r, Spine F s t m f := by
  induction n generalizing s p with
  | zero =>
    exact ⟨p, le_rfl, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨t, ht, w, he, hw⟩ := make_row F s p r m
    subst s
    obtain ⟨u, hu, g, hg⟩ := ih w.stem t
    let f : Fin (n+1) → Row Q V r := Fin.cons w g
    refine ⟨u, hu.trans ht, f, ?_, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa [f] using hw.restrict hu
      | succ i => simpa [f] using hg.rows i
    · intro i
      cases i using Fin.cases with
      | zero => simp [f]
      | succ i => simpa [f] using (hw.pref none).trans (hg.start i)
    · intro i j lt
      cases j using Fin.cases with
      | zero => exact ((not_lt_of_ge (Fin.zero_le i)) lt).elim
      | succ j =>
        cases i using Fin.cases with
        | zero => simpa [f] using hg.start j
        | succ i => simpa [f] using hg.linked i j (Fin.succ_lt_succ_iff.mp lt)
    · intro i
      cases i using Fin.cases with
      | zero => simp [f]
      | succ i =>
        simp only [f, Fin.cons_succ, Fin.val_succ, Nat.cast_add, Nat.cast_one]
        linarith [hg.spend i, hw.step_cost]

def results (f : Fin n → Row Q V r) : Table Q V n r :=
  fun i a => ((f i).report a).value

/-- Positive answers persist through the change of cap, since only
the stem of a trial occurs in the machine's input. -/
theorem Spine.coherent (h : Spine F s p m f) : Coherent (results f) := by
  refine ⟨fun i a q => (h.rows i).agree a q, ?_⟩
  intro i j lt a q v hv
  have e := (h.rows i).valid none _ le_rfl _ le_rfl q
  have he : (f i).stem <+: ((f j).report a).leaf.stem :=
    (h.linked i j lt).trans ((h.rows j).pref a)
  have eq := F.persist _ _ p p q v he le_rfl (e.trans hv)
  exact ((h.rows j).valid a _ le_rfl _ le_rfl q).symm.trans eq

/-- The local allowance on every trial, including at the last step,
fits under the original cap. -/
theorem Spine.below {x : Condition} (h : Spine F x.stem p m f)
    (budget : (n : ℚ) * (2 * fee m) ≤ x.budget) (i) (a) :
    ((f i).report a).leaf ≤ x := by
  refine ⟨(h.start i).trans ((h.rows i).pref a), ?_⟩
  have hi : (i.val : ℚ) + 1 ≤ n := by
    rw [← Nat.cast_succ]
    exact Nat.cast_le.mpr i.isLt
  have lim := mul_le_mul_of_nonneg_right hi (mul_nonneg (le_of_lt zero_lt_two)
    (le_of_lt (fee_pos m)))
  unfold Condition.cap
  have rlim := (h.rows i).bound a
  unfold Condition.cap at rlim
  linarith [h.spend i]

end SJT

#print axioms SJT.make_spine
#print axioms SJT.Spine.coherent
#print axioms SJT.Spine.below
