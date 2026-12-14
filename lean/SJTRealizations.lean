import SJTCapture
import SJTCutoff

/-!
# From finite records to realizations and an expansion with both estimates

A computation uses one distinguished stream and a family of parameter
streams. It observes finite words only. Monotonicity under extension
of an observed word is precisely the persistence of a halting result.
Queries that ignore the distinguished stream are allowed.

The last theorem chooses the branching parameters before the query
band. The resulting finite lists cover actual computations on all
realizations of the leaves and of the common parameter refinements.
-/

namespace SJT
open scoped ENNReal
open scoped Classical

theorem initial_mono (a : Stream) {i j : ℕ} (h : i ≤ j) :
    initial a i <+: initial a j := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (List.prefix_append _ _)

def Realizes (a : Stream) (x : Condition) : Prop :=
  (∃ i, initial a i = x.stem) ∧ ∀ j, cost (initial a j) < x.cap

def prepend (z : ℕ × ℕ) (a : Stream) : Stream
  | 0 => z
  | i+1 => a i

theorem initial_prepend (z : ℕ × ℕ) (a : Stream) (i : ℕ) :
    initial (prepend z a) (i+1) = z :: initial a i := by
  induction i with
  | zero => simp [initial, prepend, marked]
  | succ i ih =>
    rw [initial, ih]
    rfl

/-- A tail beginning with exponent k+1 and increasing by one at
each step leaves a positive margin at every finite length. -/
theorem tail_cost (k n : ℕ) :
    cost (initial (fun i => (k+i,0)) n) + 1 / (2:ℚ)^(k+n) = 1 / (2:ℚ)^k := by
  induction n with
  | zero => simp [cost, initial]
  | succ n ih =>
    rw [initial, cost_marked, fee, ← Nat.add_assoc, pow_succ]
    have hd : 1 / ((2:ℚ)^(k+n) * 2) = 1 / (2:ℚ)^(k+n) / 2 := by rw [div_div]
    linarith

/-- Every condition admits an infinite realization. Strict partial
budget constraints, even very small ones, cause no dead ends. -/
theorem inhabited_condition (x : Condition) : ∃ a, Realizes a x := by
  obtain ⟨w,b,hb⟩ := x
  induction w with
  | nil =>
    obtain ⟨k,hk⟩ := exists_nat_gt (1/b)
    have h : 1 / b < (2:ℚ)^k :=
      lt_trans hk (by exact_mod_cast (Nat.lt_two_pow_self (n := k)))
    have l : 1/(2:ℚ)^k < b := (div_lt_iff₀ (by positivity : 0 < (2:ℚ)^k)).mpr
      (by rw [mul_comm]; exact (div_lt_iff₀ hb).mp h)
    refine ⟨fun i => (k+i,0), ⟨0,rfl⟩, ?_⟩
    intro j
    simp only [Condition.cap, show cost [] = 0 by simp [cost], zero_add]
    exact lt_trans (lt_add_of_pos_right _ (by positivity : 0 < 1/(2:ℚ)^(k+j)))
      ((tail_cost k j).trans_lt l)
  | cons z w ih =>
    obtain ⟨a, ⟨i,hi⟩, ha⟩ := ih
    refine ⟨prepend z a, ⟨i+1, by rw [initial_prepend, hi]⟩, ?_⟩
    intro j
    cases j with
    | zero =>
      have hw : 0 < cost w + b := lt_of_le_of_lt
        (show 0 ≤ cost (initial a 0) by simp [initial, cost]) (ha 0)
      change cost [] < cost (z :: w) + b
      simp only [cost, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_assoc]
      exact add_pos (fee_pos _) hw
    | succ j =>
      rw [initial_prepend]
      have he : cost (initial a j) < cost w + b := ha j
      change cost (z :: initial a j) < cost (z :: w) + b
      simpa only [cost, List.map_cons, List.sum_cons, add_assoc] using add_lt_add_left he (fee z.1)

/-- After any observed prefix, there is a refinement extending
both that observation and the stem of the condition. -/
theorem Realizes.refinement {a : Stream} {x : Condition} (ha : Realizes a x) (i : ℕ) :
    ∃ y ≤ x, initial a i <+: y.stem := by
  obtain ⟨⟨j, he⟩, h⟩ := ha
  let w := initial a (max i j)
  let y : Condition := ⟨w, x.cap - cost w, sub_pos.mpr (h _)⟩
  have hs : x.stem <+: w := he ▸ initial_mono a (le_max_right i j)
  have hc : y.cap ≤ x.cap := by
    change cost w + (x.cap - cost w) ≤ x.cap
    linarith
  exact ⟨y, ⟨hs, hc⟩, initial_mono a (le_max_left _ _)⟩

structure Computation (I Q V : Type) where
  run : Word → (I → Word) → Q → Option V
  stays (w u : Word) (p t : I → Word) (q : Q) (v : V) :
    w <+: u → (∀ i, p i <+: t i) → run w p q = some v → run u t q = some v

variable {I Q V J : Type} {r n m : ℕ}

def Computation.machine (G : Computation I Q V) : Machine (I → Condition) Q V where
  ask := fun s p => G.run s (fun i => (p i).stem)
  persist := fun _ _ _ _ _ _ h h' =>
    G.stays _ _ _ _ _ _ h (fun i => Condition.pref (h' i))

def Halts (G : Computation I Q V) (a : Stream) (b : I → Stream) (q : Q) (v : V) : Prop :=
  ∃ (j : ℕ) (k : I → ℕ), G.run (initial a j) (fun i => initial (b i) (k i)) q = some v

theorem Halts.inside {G : Computation I Q V} {a b q v} (halt : Halts G a b q v)
    {x : Condition} {p : I → Condition} (ha : Realizes a x) (hb : ∀ i, Realizes (b i) (p i)) :
    ∃ y ≤ x, ∃ t ≤ p, G.machine.ask y.stem t q = some v := by
  obtain ⟨j, k, e⟩ := halt
  obtain ⟨y, hy, hy'⟩ := ha.refinement j
  choose u hu hu' using (fun i => (hb i).refinement (k i))
  exact ⟨y, hy, u, hu, G.stays _ _ _ _ _ _ hy' hu' e⟩

/-- Even a negative decision holds on *all* the streams inside it. -/
theorem computation_iff {G : Computation I Q V} {x : Condition} {p : I → Condition}
    {q : Q} (fixed : Fixed G.machine x p q) {a : Stream} {b : I → Stream}
    (ha : Realizes a x) (hb : ∀ i, Realizes (b i) (p i)) (v : V) :
    Halts G a b q v ↔ G.machine.ask x.stem p q = some v := by
  constructor
  · intro h
    obtain ⟨y, hy, t, ht, e⟩ := h.inside ha hb
    exact (fixed _ _ hy ht).symm.trans e
  · intro e
    obtain ⟨j, hj⟩ := ha.1
    choose k hk using fun i => (hb i).1
    refine ⟨j, k, ?_⟩
    rw [hj, show (fun i => initial (b i) (k i)) = (fun i => (p i).stem) from funext hk]
    exact e

/-- A capped expansion for simultaneous computations with common
parameters, including the probability estimate for the two colors. -/
theorem expansion_with_tests (I V J : Type) [Fintype J] (x : Condition) (p : I → Condition)
    (g : ℕ → ℕ) (hg : Escapes g) (a s : ℕ) (hb : x.budget = 1/(2:ℚ)^a) :
    ∃ (r n m : ℕ), 0 < r ∧ 0 < n ∧ (∃ d : ℕ, n = 2^d) ∧
      ∀ B : Finset ℕ, (∀ e ∈ B, Fintype.card J ≤ g e) →
      ∀ G : Computation I (Query B J) V,
      ∃ t ≤ p, ∃ E : Expansion (Query B J) V n r,
        Correct G.machine x t m (tightSet B J r g) E ∧
        (∀ b, (s:ℚ)+2 ≤ (E.colors b).card * fee m) ∧
        (∀ b, fair widthOf (miss widthOf (E.colors b)) ≤ (2:ℝ≥0∞)⁻¹ ^ (s+2)) ∧
        (∀ e : ↥B, (lists E e).card ≤ g e.val) ∧
        ∀ z ∈ E.ids, ∀ (X : Stream) (Y : I → Stream),
          Realizes X (E.leaf z) → (∀ i, Realizes (Y i) (t i)) →
          ∀ (e : ↥B) (j : J) (v : V), Halts G X Y (e,j) v → v ∈ lists E e := by
  obtain ⟨r, n, m, hr, hn, dy, ex⟩ := uniform_band (I → Condition) V J x p g hg a s hb
  refine ⟨r, n, m, hr, hn, dy, ?_⟩
  intro B hB G
  obtain ⟨t, ht, E, ok, mass, width'⟩ := ex B hB G.machine
  refine ⟨t, ht, E, ok, mass, ?_, width', ?_⟩
  · intro b
    apply miss_constant _ _ m
    · intro w hw
      obtain ⟨z, hz, _, rfl⟩ := ok.realized b w hw
      obtain ⟨u, l, e⟩ := (ok.marked_leaf z hz).2.2.2
      rw [e, width_marked]
    · simpa only [Nat.cast_add, Nat.cast_ofNat] using mass b
  · intro z hz X Y hx hy e j v he
    have eq := (computation_iff (ok.fixed z hz (e,j)) hx hy v).mp he
    exact list_covers ok z hz _ le_rfl _ le_rfl _ _ _ eq

end SJT

#print axioms SJT.initial_mono
#print axioms SJT.initial_prepend
#print axioms SJT.tail_cost
#print axioms SJT.inhabited_condition
#print axioms SJT.Realizes.refinement
#print axioms SJT.Halts.inside
#print axioms SJT.computation_iff
#print axioms SJT.expansion_with_tests
