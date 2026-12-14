import SJTCutoff
import Mathlib.Data.Finset.Lattice.Fold

/-!
# A common slow order

The family F can include partial functions that are not orders at all.
At each positive level the construction needs one witness for every
successful search among the first finitely many indices. The proof
does not assume a uniform enumeration of total computable orders.
-/
namespace SJT
open Finset
open scoped Classical

abbrev PartialFamily := ℕ → ℕ → Option ℕ

def Listed (F : PartialFamily) (h : ℕ → ℕ) := ∃ i, ∀ e, F i e = some (h e)

def OrderBound (h : ℕ → ℕ) := (∀ e, 0 < h e) ∧ Monotone h ∧ Escapes h

def Reaches (F : PartialFamily) (i j e : ℕ) := ∃ z ≥ j, F i e = some z

noncomputable def witness (F : PartialFamily) (i j : ℕ) :=
  if h : ∃ e, Reaches F i j e then h.choose else 0

noncomputable def threshold (F : PartialFamily) : ℕ → ℕ
  | 0 => 0
  | k+1 => max (threshold F k) ((range (k+3)).sup (fun i => witness F i (k+2))) + 1

theorem increasing_thresholds (F : PartialFamily) : StrictMono (threshold F) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [threshold]
  omega

theorem reaches_threshold {F : PartialFamily} {h : ℕ → ℕ} {i : ℕ} (phi : ∀ e, F i e = some (h e))
    (ord : OrderBound h) (k : ℕ) (hi : i ≤ k+2) {e} (he : threshold F (k+1) ≤ e) :
    k+2 ≤ h e := by
  obtain ⟨d,hd⟩ := ord.2.2 (k+2)
  have ex : ∃ u, Reaches F i (k+2) u := ⟨d,h d,hd d le_rfl,phi d⟩
  have reached : Reaches F i (k+2) (witness F i (k+2)) := by
    rw [witness,dif_pos ex]
    exact ex.choose_spec
  obtain ⟨v,hv,eq⟩ := reached
  rw [phi, Option.some.injEq] at eq
  have le : witness F i (k+2) ≤ (range (k+3)).sup (fun j => witness F j (k+2)) :=
    le_sup (f := fun j => witness F j (k+2)) (mem_range.mpr (by omega))
  rw [threshold] at he
  exact hv.trans (eq ▸ ord.2.1 (by omega : witness F i (k+2) ≤ e))

theorem slow_order (F : PartialFamily) :
    ∃ g, OrderBound g ∧ (∀ j e, g e < j+1 ↔ e < threshold F j) ∧
      ∀ h, Listed F h → OrderBound h → ∃ a, ∀ e ≥ a, g e ≤ h e := by
  have hit (e : ℕ) : ∃ j, e < threshold F j :=
    ⟨e+1, (Nat.lt_succ_self e).trans_le ((increasing_thresholds F).id_le _)⟩
  let g (e : ℕ) := Nat.find (hit e)
  have above (e) : e < threshold F (g e) := Nat.find_spec (hit e)
  have iff' (j e) : g e < j+1 ↔ e < threshold F j :=
    ⟨fun lt => (above e).trans_le ((increasing_thresholds F).monotone
      (Nat.le_of_lt_succ lt)), fun lt => Nat.lt_succ_of_le (Nat.find_min' (hit e) lt)⟩
  have escapes : Escapes g := by
    intro d
    refine ⟨threshold F d,fun e he => ?_⟩
    exact le_of_not_gt (fun lt => (not_lt.mpr he) ((iff' d e).mp (Nat.lt_succ_of_lt lt)))
  have pos (e) : 0 < g e := by
    by_contra! nonpos
    exact (Nat.not_lt_zero e) ((iff' 0 e).mp (Nat.lt_succ_of_le nonpos))
  have ordered : Monotone g := by
    intro e d hed
    exact Nat.find_min' (hit e) (hed.trans_lt (above d))
  refine ⟨g,⟨pos,ordered,escapes⟩,iff',?_⟩
  rintro h ⟨i,phi⟩ ord
  obtain ⟨a,ha⟩ := escapes (i+2)
  refine ⟨a,fun e he => ?_⟩
  have hi := ha e he
  obtain ⟨k,hk⟩ : ∃ k, g e = k+2 := ⟨g e-2,by omega⟩
  have l : threshold F (k+1) ≤ e := le_of_not_gt (fun lt => by
    have := (iff' (k+1) e).mpr lt
    omega)
  rw [hk]
  exact reaches_threshold phi ord k (by omega) l

end SJT

#print axioms SJT.increasing_thresholds
#print axioms SJT.reaches_threshold
#print axioms SJT.slow_order
