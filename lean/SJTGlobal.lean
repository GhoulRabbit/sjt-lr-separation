import SJTPaths

/-!
# One table works, up to finite changes, for every finite tuple

The same table is fixed before the tuple or the eventual upper
bound is known. The finite changes are existential and can depend
on both of them. The construction here makes no computability claim.
-/
namespace SJT
open Function Set Filter
open scoped Classical
variable {k : ℕ} {G : Program} {g : ℕ → ℕ}

noncomputable def Program.answer (G : Program) (x : Fin (k+1) → Stream) (e : ℕ) : Option ℕ :=
  if h : ∃ v, G.outputs x e v then some h.choose else none

theorem Program.answer_iff (x : Fin (k+1) → Stream) (e v : ℕ) :
    G.answer x e = some v ↔ G.outputs x e v := by
  rw [Program.answer]
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec, fun hv => Program.unique h.choose_spec hv⟩
  next h => exact ⟨(fun e => nomatch e), fun hv => (h ⟨v,hv⟩).elim⟩

/-- Every fixed tuple of distinct paths eventually lies in distinct
old positions. This does not require a separation bound uniform in
the tuple. -/
theorem separate_tuple (x : Fin (k+1) → Stream) (inj : Injective x) :
    ∃ d : ℕ, ∀ i j, initial (x i) d = initial (x j) d → i = j := by
  suffices ∀ᶠ d : ℕ in atTop, ∀ i j, initial (x i) d = initial (x j) d → i = j from this.exists
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases e : i = j
  · exact Eventually.of_forall (fun _ _ => e)
  have h : x i ≠ x j := fun hx => e (inj hx)
  obtain ⟨n,ne⟩ := Function.ne_iff.mp h
  filter_upwards [eventually_ge_atTop (n+1)] with d hd
  intro he
  have lt : n < (initial (x i) d).length := by simpa using hd
  exact False.elim (ne (((initial_get _ _ n lt).symm.trans (List.getElem_of_eq he lt)).trans
    (initial_get _ _ _ _)))

def Common (G : Program) (g : ℕ → ℕ) (P : Set Stream) (T : ℕ → Finset ℕ) : Prop :=
  (∀ e, (T e).card ≤ g e) ∧
    ∀ k (x : Fin (k+1) → Stream), Injective x → (∀ i, x i ∈ P) →
      ∀ h : ℕ → ℕ, (∀ e, 0 < h e) → (∃ a, ∀ e ≥ a, g e ≤ h e) →
        ∃ (W : ℕ → Finset ℕ) (d : ℕ), (∀ e, (W e).card ≤ h e) ∧
          (∀ e v, G.outputs x e v → v ∈ W e) ∧ ∀ e ≥ d, W e = T e

namespace Forest
variable (A : Forest G g)

theorem coverage (x : Fin (k+1) → Stream) (inj : Injective x) (hx : ∀ i, x i ∈ A.paths) :
    ∃ u, ∀ s ≥ u, ∀ e, M (A.L s) ≤ g e → g e < M (A.L (s+1)) →
      ∀ v, G.answer x e = some v → v ∈ (A.report s).lists e := by
  obtain ⟨d,distinct⟩ := separate_tuple x inj
  obtain ⟨u,hu⟩ := A.long d
  refine ⟨u,fun s hs e lo top v hv => ?_⟩
  choose a ha ba using fun i => hx i (s+1)
  have real := fun i => A.realizes (hx i) _ _ (ha i) (ba i)
  have old (i) : Begins (x i) (A.node s (parent (A.L s) (a i))).stem :=
    (ba i).shorter (Condition.pref (A.previous (ha i)))
  have diff : Injective (fun i => parent (A.L s) (a i)) := by
    intro i j eq
    have h := old i
    change parent (A.L s) (a i) = parent (A.L s) (a j) at eq
    rw [eq] at h
    exact distinct i j (h.agree (old j) _ (hu s hs _ (parent_le _ _)))
  exact (A.step s).covers k x a ha real diff e lo top v ((Program.answer_iff _ _ _).mp hv)

theorem common_lists (hg : Escapes g) (pg : ∀ e, 0 < g e) :
    ∃ T, Common G g A.paths T ∧
      ∀ e s, Assigned (fun t => M (A.L t)) g e s → T e = (A.report s).lists e := by
  let C s := M (A.L s)
  have lo : ∀ e, C 0 ≤ g e := by
    intro e
    have hL : A.L 0 = 0 := by rw [L,A.start]; rfl
    rw [show C 0 = M (A.L 0) from rfl, hL, one_tuple]
    exact pg e
  obtain ⟨T,width,read,ok⟩ := single_table C (fun s => C (s+1)) g
    (more_tuples.comp A.inc) lo hg (fun _ => le_rfl)
    (fun s => (A.report s).lists) (fun s => (A.step s).short)
  refine ⟨T,⟨width,?_⟩,read⟩
  intro k x inj hx h ph big
  obtain ⟨W,d,hw,eq⟩ := ok (G.answer x) (A.coverage x inj hx) h ph big
  exact ⟨W,d,hw.1,fun e v hv => hw.2 e v ((Program.answer_iff _ _ _).mpr hv),eq⟩

end Forest
end SJT

#print axioms SJT.Program.answer_iff
#print axioms SJT.separate_tuple
#print axioms SJT.Forest.coverage
#print axioms SJT.Forest.common_lists
