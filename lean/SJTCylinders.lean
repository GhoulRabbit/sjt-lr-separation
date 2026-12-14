import SJTRealizations
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Limits of finite records and cylinders of streams
-/
namespace SJT
open Set Filter Topology
open scoped Classical

@[simp] theorem initial_length (a : Stream) (n : ℕ) : (initial a n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [initial, marked, ih]

theorem initial_get (a : Stream) (n i : ℕ) (hi : i < (initial a n).length) :
    (initial a n)[i] = a i := by
  have lt : i < n := by simpa using hi
  have sub := initial_mono a (show i+1 ≤ n from lt)
  have le : i < (initial a (i+1)).length := by simp
  rw [← sub.getElem le]
  simp [initial, marked, List.getElem_append_right]

def Begins (a : Stream) (w : Word) : Prop := initial a w.length = w

theorem begins_initial (a : Stream) (n) : Begins a (initial a n) := by
  simp [Begins]

variable {a b : Stream} {w v : Word}

theorem Begins.shorter (h : Begins a w) (hv : v <+: w) : Begins a v := by
  have g := initial_mono a hv.length_le
  rw [show initial a w.length = w from h] at g
  unfold Begins
  rw [List.prefix_iff_eq_take.mp g, initial_length]
  exact (List.prefix_iff_eq_take.mp hv).symm

theorem Begins.longer (h : Begins a w) (n : ℕ) (le : w.length ≤ n) : w <+: initial a n := by
  exact (show initial a w.length = w from h) ▸ initial_mono a le

theorem Begins.common (h : Begins a w) (hv : Begins a v) :
    ∃ u : Word, w <+: u ∧ v <+: u :=
  ⟨initial a (max w.length v.length),h.longer _ (le_max_left _ _),hv.longer _ (le_max_right _ _)⟩

theorem Begins.get (h : Begins a w) (i) (hi : i < w.length) : w[i] = a i := by
  have eq : w = initial a w.length := Eq.symm h
  exact (List.getElem_of_eq eq hi).trans (initial_get a _ i _)

theorem begins_iff : Begins a w ↔ ∀ i, ∀ h : i < w.length, w[i] = a i := by
  refine ⟨fun h => h.get, fun H => List.ext_getElem (initial_length _ _) ?_⟩
  intro i h1 h2
  rw [initial_get, H i h2]

theorem Begins.take (h : Begins a w) (n) (le : n ≤ w.length) : initial a n = w.take n := by
  have eq : initial a w.length = w := h
  have p := List.prefix_iff_eq_take.mp (initial_mono a le)
  rwa [initial_length, eq] at p

theorem Begins.agree (h : Begins a w) (hb : Begins b w)
    (n) (le : n ≤ w.length) : initial a n = initial b n := by rw [h.take n le, hb.take n le]

theorem cost_mono (h : v <+: w) : cost v ≤ cost w := by
  obtain ⟨s,rfl⟩ := h
  rw [cost_append]
  exact le_add_of_nonneg_right (List.sum_nonneg (by
    intro r hr
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hr
    exact (fee_pos _).le))

theorem fuse (z : ℕ → Word) (mono : ∀ i j, i ≤ j → z i <+: z j)
    (grows : ∀ i, i ≤ (z i).length) : ∃ x, ∀ n, Begins x (z n) := by
  let x : Stream := fun i => (z (i+1))[i]'(grows (i+1))
  refine ⟨x,fun n => begins_iff.mpr ?_⟩
  intro i hi
  exact ((mono n _ (le_max_left n (i+1))).getElem hi).trans
    ((mono (i+1) _ (le_max_right n (i+1))).getElem (show i < _ from grows _)).symm

theorem cylinder_clopen (n) (w : Word) : IsClopen {a : Stream | initial a n = w} := by
  by_cases len : w.length = n
  · subst n
    have eq : {a : Stream | initial a w.length = w} =
        ⋂ i : Fin w.length, {a : Stream | a i = w[i.val]} := by
      ext a
      change Begins a w ↔ _
      rw [begins_iff,mem_iInter]
      exact ⟨fun h i => (h i.val i.isLt).symm, fun h i hi => (h ⟨i,hi⟩).symm⟩
    rw [eq]
    constructor
    · apply isClosed_iInter
      intro i
      exact isClosed_eq (continuous_apply i.val) continuous_const
    · apply isOpen_iInter_of_finite
      intro i
      exact (show Continuous (fun a : Stream => a i.val) from continuous_apply _).isOpen_preimage _
        (isOpen_discrete ({w[i.val]} : Set (ℕ × ℕ)))
  · have eq : {a : Stream | initial a n = w} = ∅ := by
      apply Set.eq_empty_of_subset_empty
      intro a ha
      exact len ((congrArg List.length (show initial a n = w from ha)).symm.trans (initial_length a n))
    rw [eq]
    exact isClopen_empty

theorem cylinder_basis {U : Set Stream} (hu : U ∈ 𝓝 a) :
    ∃ d, ∀ b, initial b d = initial a d → b ∈ U := by
  by_contra! h
  choose f hf no using h
  have conv : Tendsto f atTop (𝓝 a) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (i+1)] with j hj
    have eq : Begins (f j) (initial a j) := by simp [Begins, hf j]
    exact (initial_get a j i (by simpa using hj)).symm.trans (eq.get i _)
  exact (conv.eventually hu).exists.elim fun n hn => no n hn

end SJT

#print axioms SJT.initial_length
#print axioms SJT.initial_get
#print axioms SJT.begins_initial
#print axioms SJT.Begins.shorter
#print axioms SJT.Begins.longer
#print axioms SJT.Begins.common
#print axioms SJT.Begins.get
#print axioms SJT.begins_iff
#print axioms SJT.Begins.take
#print axioms SJT.Begins.agree
#print axioms SJT.cost_mono
#print axioms SJT.fuse
#print axioms SJT.cylinder_clopen
#print axioms SJT.cylinder_basis
