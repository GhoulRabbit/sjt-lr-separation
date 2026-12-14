import SJTPerfect

/-!
# Choices of a path with prescribed colors

The selection rule has a fallback at every stage and is fixed before
the component avoided by the tape is known. The path determines the
data bits even when tapes differ. No oracle indices are formalized.
-/
namespace SJT
open Function Set Filter Topology
open scoped Classical ENNReal

abbrev Data := ℕ → Bool
abbrev RealTape := Tape widthOf

namespace Forest
variable {G : Program} {g : ℕ → ℕ} (A : Forest G g)

/-- Choose one child for a requested color whether or not any
of its marks gives a hit. No threshold or randomness hypothesis
enters this statement. -/
theorem pick (R : RealTape) (s : ℕ) (b : Bool) :
    ∃ i, A.L s ≤ i ∧ i ≤ A.L (s+1) ∧
      ∃ w ∈ A.marks s b, w <+: (A.node (s+1) i).stem ∧
        (R ∉ avoid A.marks s b → R ∈ hit widthOf w) := by
  have ex : ∃ w ∈ A.marks s b, R ∉ avoid A.marks s b → R ∈ hit widthOf w := by
    by_cases h : R ∈ avoid A.marks s b
    · obtain ⟨w,hw⟩ := (A.step s).nonempty b
      exact ⟨w,hw,fun hn => (hn h).elim⟩
    · by_contra no
      exact h (fun w hw win => no ⟨w, hw, fun _ => win⟩)
  obtain ⟨w,hw,win⟩ := ex
  obtain ⟨_,i,li,hi,pre⟩ := (A.step s).marked b w hw
  exact ⟨i,li,hi,w,hw,pre,win⟩

noncomputable def choice (R : RealTape) (D : Data) (n s : ℕ) :=
  (A.pick R s (D n)).choose

theorem choice_ok (R : RealTape) (D : Data) (n s) :
    A.L s ≤ A.choice R D n s ∧ A.choice R D n s ≤ A.L (s+1) :=
  ⟨(A.pick R s (D n)).choose_spec.1,(A.pick R s (D n)).choose_spec.2.1⟩

noncomputable def visit (R : RealTape) (D : Data) (n : ℕ) := visits 0 (A.choice R D) n

theorem visit_eq (R : RealTape) (D : Data) (n) :
    A.visit R D (n+1) = A.visit R D n + 1 + A.choice R D n (A.visit R D n) :=
  rfl

noncomputable def code (R : RealTape) (D : Data) :=
  (A.selected 0 (A.choice R D) (A.choice_ok R D)).choose

theorem code_mem (R : RealTape) (D : Data) : A.code R D ∈ A.paths :=
  (A.selected 0 (A.choice R D) (A.choice_ok R D)).choose_spec.1

theorem code_branch (R : RealTape) (D : Data) (n) :
    Begins (A.code R D) (A.node (A.visit R D n + 1) (A.choice R D n (A.visit R D n))).stem :=
  (A.selected 0 (A.choice R D) (A.choice_ok R D)).choose_spec.2.2 n

theorem code_head (R : RealTape) (D : Data) (n) :
    Begins (A.code R D) (A.node (A.visit R D n) 0).stem := by
  have sub := A.previous (A.choice_ok R D n (A.visit R D n)).2
  rw [parent,if_neg (not_lt.mpr (A.choice_ok R D n _).1)] at sub
  exact (A.code_branch R D n).shorter (Condition.pref sub)

theorem visit_length (R : RealTape) (D : Data) (n) :
    n ≤ (A.node (A.visit R D n) 0).stem.length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [visit_eq]
    have ok := A.choice_ok R D n (A.visit R D n)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (lt_of_lt_of_le
      ((A.step _).proper _ ok.1 ok.2) (Condition.pref (A.reaches_head _ _ ok.2)).length_le))

theorem code_mark (R : RealTape) (D : Data) (n s) (e : A.visit R D n = s) :
    ∃ w ∈ A.marks s (D n), Begins (A.code R D) w ∧
      (R ∉ avoid A.marks s (D n) → R ∈ hit widthOf w) := by
  subst s
  obtain ⟨w,hw,sub,hit'⟩ := (A.pick R (A.visit R D n) (D n)).choose_spec.2.2
  exact ⟨w,hw,(A.code_branch R D n).shorter sub,hit'⟩

theorem same_visits {R S : RealTape} {D E : Data}
    (eq : A.code R D = A.code S E) (n) : A.visit R D n = A.visit S E n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have br := A.code_branch R D n
    rw [eq,ih] at br
    rw [visit_eq,visit_eq,ih]
    have e := A.equal_index _ _ _ (A.choice_ok R D n (A.visit S E n)).2
      (A.choice_ok S E n _).2 br (A.code_branch S E n)
    rw [e]

theorem recover {R S : RealTape} {D E : Data} (eq : A.code R D = A.code S E) : D = E := by
  funext n
  obtain ⟨w,hw,bw,_⟩ := A.code_mark R D n _ (A.same_visits eq n)
  obtain ⟨v,hv,bv,_⟩ := A.code_mark S E n _ rfl
  rw [eq] at bw
  obtain ⟨u,hu,hu'⟩ := bw.common bv
  exact ((A.step _).incompatible _ _ _ _ hw hv _ hu hu').2

theorem code_local (R : RealTape) (D E : Data) (n : ℕ) (ok : ∀ i < n, D i = E i) :
    initial (A.code R D) n = initial (A.code R E) n := by
  have he : A.visit R D n = A.visit R E n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [visit_eq,visit_eq,ih (fun i h => ok i (Nat.lt_succ_of_lt h))]
      simp only [choice, ok n (Nat.lt_succ_self n)]
  have h := A.code_head R D n
  rw [he] at h
  exact h.agree (A.code_head R E n) _ (A.visit_length R E n)

theorem code_continuous (R : RealTape) : Continuous (A.code R) := by
  apply continuous_iff_continuousAt.mpr
  intro D
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  have ev : ∀ᶠ E : Data in 𝓝 D, ∀ j ∈ Finset.range (i+1), D j = E j := by
    apply (Finset.eventually_all _).mpr
    intro j _
    have op : IsOpen {E : Data | D j = E j} := by
      rw [show {E : Data | D j = E j} = {E : Data | E j = D j} from Set.ext fun _ => eq_comm]
      exact (show Continuous (fun E : Data => E j) from continuous_apply j).isOpen_preimage _
        (isOpen_discrete ({D j} : Set Bool))
    exact op.mem_nhds rfl
  filter_upwards [ev] with E h
  have eq := A.code_local R D E (i+1) (fun j hj => h j (Finset.mem_range.mpr hj))
  have hi : i < (initial (A.code R D) (i+1)).length := by simp
  exact ((initial_get _ _ i hi).symm.trans (List.getElem_of_eq eq hi)).trans (initial_get _ _ _ _)

/-- All sufficiently late visits are successful. The bound on the
index of the hit comes from the growth of the actual visited stems. -/
theorem code_captured (R : RealTape) (l : ℕ) (pass : R ∉ treeOpen A.marks l) (D : Data)
    (d : ℕ) : R ∈ pathOpen (A.code R D) d := by
  apply infinitely_many (fun i => hit widthOf (atRecord (A.code R D) i)) R _ d
  apply Set.infinite_of_forall_exists_gt
  intro i
  let n := max (i+1) l
  let s := A.visit R D n
  have late' : l ≤ s := (le_max_right _ _).trans ((later 0 (A.choice R D)).id_le n)
  obtain ⟨w,hw,bw,hit'⟩ := A.code_mark R D n s rfl
  have win := hit' (eventually_both _ _ pass s late' _)
  have lt : i+1 < w.length := lt_of_le_of_lt
    ((le_max_left (i+1) l).trans (A.visit_length R D n)) ((A.step s).marked _ _ hw).1
  refine ⟨w.length-1,?_,by omega⟩
  change R ∈ hit widthOf (initial (A.code R D) (w.length-1+1))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ w.length),show initial (A.code R D) w.length = w from bw]
  exact win

end Forest
end SJT

#print axioms SJT.Forest.pick
#print axioms SJT.Forest.choice_ok
#print axioms SJT.Forest.visit_eq
#print axioms SJT.Forest.code_mem
#print axioms SJT.Forest.code_branch
#print axioms SJT.Forest.code_head
#print axioms SJT.Forest.visit_length
#print axioms SJT.Forest.code_mark
#print axioms SJT.Forest.same_visits
#print axioms SJT.Forest.recover
#print axioms SJT.Forest.code_local
#print axioms SJT.Forest.code_continuous
#print axioms SJT.Forest.code_captured
