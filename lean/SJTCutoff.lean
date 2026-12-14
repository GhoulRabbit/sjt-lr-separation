import SJTBands

/-!
# Actual and provisional cutoffs

C(s) denotes the number of old tuples and U(s) a provisional upper
bound for the next count. A stage has reports throughout a provisional
band, but only uses reports below the actual new count. The patching
statement makes the order of the quantifiers over paths and orders
explicit. It asserts no effectiveness of finding the finite exceptions.
-/
namespace SJT
open Finset
open scoped Classical

def Assigned (C g : ℕ → ℕ) (e s : ℕ) : Prop :=
  C s ≤ g e ∧ g e < C (s+1)

theorem unique_stage {C g : ℕ → ℕ} (inc : StrictMono C)
    (initial : ∀ e, C 0 ≤ g e) (e : ℕ) :
    ∃! s, Assigned C g e s := by
  have h : ∃ i, g e < C i := ⟨g e + 1, (Nat.lt_succ_self _).trans_le (inc.id_le _)⟩
  let k := Nat.find h
  have top : g e < C k := Nat.find_spec h
  have pos : 0 < k := Nat.pos_of_ne_zero (by
    intro eq
    rw [eq] at top
    exact (not_le.mpr top) (initial e))
  have lo : C (k - 1) ≤ g e := le_of_not_gt (Nat.find_min h (by change k-1 < k; omega))
  have hi : g e < C (k-1+1) := by rwa [Nat.sub_add_cancel pos]
  refine ⟨k-1, ⟨lo, hi⟩, ?_⟩
  intro s hs
  have l : s < k := inc.lt_iff_lt.mp (hs.1.trans_lt top)
  have u : k ≤ s+1 := Nat.find_min' h hs.2
  omega

theorem stage_late {C g : ℕ → ℕ} (inc : StrictMono C) (hg : Escapes g)
    (s : ℕ) :
    ∃ a, ∀ e ≥ a, ∀ i, Assigned C g e i → s ≤ i := by
  obtain ⟨a, ha⟩ := hg (C s)
  refine ⟨a, fun e he i hi => ?_⟩
  have le := inc.lt_iff_lt.mp ((ha e he).trans_lt hi.2)
  omega

theorem finite_band (g : ℕ → ℕ) (hg : Escapes g) (l u : ℕ) :
    ∃ I : Finset ℕ, ∀ e, e ∈ I ↔ l ≤ g e ∧ g e < u := by
  obtain ⟨a, ha⟩ := hg u
  refine ⟨(range a).filter (fun e => l ≤ g e ∧ g e < u), ?_⟩
  intro e
  rw [mem_filter, mem_range]
  exact ⟨And.right, fun h => ⟨lt_of_not_ge (fun z => (not_le.mpr h.2) (ha e z)), h⟩⟩

variable {V : Type}

def Traces (A : ℕ → Option V) (T : ℕ → Finset V) (h : ℕ → ℕ) : Prop :=
  (∀ e, (T e).card ≤ h e) ∧ (∀ e v, A e = some v → v ∈ T e)

/-- The reports A can vary with the path tuple. The common lists
are chosen before that tuple. Only finitely many replacements are
needed after the tuple and the external order have been chosen. -/
theorem single_table (C U g : ℕ → ℕ) (inc : StrictMono C)
    (initial : ∀ e, C 0 ≤ g e) (hg : Escapes g)
    (upper : ∀ s, C (s+1) ≤ U s)
    (B : ℕ → ℕ → Finset V)
    (widths : ∀ s e, C s ≤ g e → g e < U s → (B s e).card ≤ g e) :
    ∃ T : ℕ → Finset V, (∀ e, (T e).card ≤ g e) ∧
      (∀ e s, Assigned C g e s → T e = B s e) ∧
      ∀ (A : ℕ → Option V),
        (∃ d, ∀ s ≥ d, ∀ e, C s ≤ g e → g e < U s →
          ∀ v, A e = some v → v ∈ B s e) →
        ∀ h : ℕ → ℕ, (∀ e, 0 < h e) → (∃ a, ∀ e ≥ a, g e ≤ h e) →
        ∃ (W : ℕ → Finset V) (d : ℕ), Traces A W h ∧ (∀ e ≥ d, W e = T e) := by
  choose f hf using (fun e => (unique_stage inc initial e).exists)
  let T (e) := B (f e) e
  have bound (e) : (T e).card ≤ g e :=
    widths _ _ (hf e).1 ((hf e).2.trans_le (upper _))
  refine ⟨T, bound, ?_, ?_⟩
  · intro e s hs
    have eq := (unique_stage inc initial e).unique (hf e) hs
    unfold T
    rw [eq]
  intro A path h hh dom
  obtain ⟨d, hd⟩ := path
  obtain ⟨a, ha⟩ := dom
  obtain ⟨b, hb⟩ := stage_late inc hg d
  let W (e) := if max a b ≤ e then T e else (A e).toFinset
  refine ⟨W, max a b, ⟨?_, ?_⟩, fun e he => if_pos he⟩
  · intro e
    unfold W
    split
    next he => exact (bound e).trans (ha e (le_trans (le_max_left _ _) he))
    next =>
      have h1 := hh e
      cases A e <;> simp
      omega
  · intro e v ev
    unfold W
    split
    next he =>
      have hbe := (le_max_right a b).trans he
      exact hd _ (hb e hbe _ (hf e)) e (hf e).1 ((hf e).2.trans_le (upper _)) v ev
    next => simp [ev]

end SJT

#print axioms SJT.unique_stage
#print axioms SJT.stage_late
#print axioms SJT.finite_band
#print axioms SJT.single_table
