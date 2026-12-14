import SJTRecords

/-!
# A branching step with one set of parameter conditions

The parameter can change between trials. Earlier outcomes remain
valid because their negative answers are asserted only with their
own budgets and with stronger common parameters.
-/

namespace SJT
open Finset
open scoped Classical

structure Report (Q V : Type) where
  leaf : Condition
  value : Q → Option V

variable {P Q V : Type} [Preorder P] {r m n : ℕ}

def Report.correct (F : Machine P Q V) (b : Report Q V) (p : P) : Prop :=
  ∀ y ≤ b.leaf, ∀ u ≤ p, ∀ q, F.ask y.stem u q = b.value q

theorem Report.correct.restrict {F : Machine P Q V} {p t : P} {b : Report Q V}
    (h : Report.correct F b p) (ht : t ≤ p) : Report.correct F b t :=
  fun y hy u hu => h y hy u (hu.trans ht)

structure Row (Q V : Type) (r : ℕ) where
  base : Word
  label : Arm r ↪ ℕ
  report : Arm r → Report Q V

def Row.stem (w : Row Q V r) := (w.report none).leaf.stem
def Row.mark (w : Row Q V r) (m : ℕ) (a : Arm r) := marked w.base m (w.label a)

structure Sound (F : Machine P Q V) (p : P) (m : ℕ) (w : Row Q V r) : Prop where
  trial (a : Arm r) : (w.report a).leaf ≤ localTrial w.base m (w.label a)
  valid (a : Arm r) : Report.correct F (w.report a) p
  agree (a : Arm r) (q : Q) :
    (∃ v, (w.report a).value q = some v) ↔ (∃ v, (w.report none).value q = some v)

variable {F : Machine P Q V} {p t : P} {w : Row Q V r}

theorem Sound.restrict (h : Sound F p m w) (ht : t ≤ p) : Sound F t m w :=
  ⟨h.trial, fun a => (h.valid a).restrict ht, h.agree⟩

theorem Sound.mark_pref (h : Sound F p m w) (a : Arm r) :
    w.mark m a <+: (w.report a).leaf.stem := Condition.pref (h.trial a)

theorem Sound.pref (h : Sound F p m w) (a : Arm r) :
    w.base <+: (w.report a).leaf.stem := (List.prefix_append _ _).trans (h.mark_pref a)

theorem Sound.bound (h : Sound F p m w) (a : Arm r) :
    (w.report a).leaf.cap ≤ cost w.base + 2 * fee m :=
  trial_cap (h.trial a)

theorem Sound.step_cost (h : Sound F p m w) :
    cost w.stem < cost w.base + 2 * fee m :=
  lt_of_lt_of_le (Condition.strict (le_refl (w.report none).leaf)) (h.bound none)

theorem Row.unique_label (w : Row Q V r) {a a' : Arm r} {u : Word}
    (ha : w.mark m a <+: u) (ha' : w.mark m a' <+: u) : a = a' := by
  have e := label_unique ha ha'
  exact w.label.injective e

/-- Apply the finite decision procedure separately at every label and
use the common final parameter to select a monochromatic family.
The profile compares only the domain of the finite answer map. -/
theorem make_row [Fintype Q] (F : Machine P Q V) (s : Word) (p : P) (r m : ℕ) :
    ∃ t ≤ p, ∃ w : Row Q V r, w.base = s ∧ Sound F t m w := by
  let R (z : Label Q r) (u : P) (b : Report Q V) :=
    b.leaf ≤ localTrial s m z.val ∧ Report.correct F b u
  let domain (b : Report Q V) := univ.filter (fun q => ∃ v, b.value q = some v)
  have choose : ∀ z u, ∃ u' ≤ u, ∃ b, R z u' b := by
    intro z u
    obtain ⟨x, hx, u', hu, hall⟩ := decide_list F univ (localTrial s m z.val) u
    refine ⟨u', hu, ⟨x, F.ask x.stem u'⟩, hx, ?_⟩
    intro y hy v hv q
    exact hall q (mem_univ q) y v hy hv
  have stable : ∀ z u b u', R z u b → u' ≤ u → R z u' b :=
    fun _ _ _ _ hb le => ⟨hb.1, hb.2.restrict le⟩
  obtain ⟨u, hu, f, x, hx, all⟩ := common_arms r R choose stable domain p
  let label : Arm r ↪ ℕ := ⟨fun a => (f a).val, fun _ _ eq => f.injective (Fin.ext eq)⟩
  refine ⟨u, hu, ⟨s, label, x⟩, rfl, fun a => (hx a).1, fun a => (hx a).2, ?_⟩
  intro a q
  have ee : q ∈ domain (x a) ↔ q ∈ domain (x none) := by rw [all a]
  simpa only [domain, mem_filter, mem_univ, true_and] using ee

end SJT

#print axioms SJT.Report.correct.restrict
#print axioms SJT.Sound.restrict
#print axioms SJT.Sound.mark_pref
#print axioms SJT.Sound.pref
#print axioms SJT.Sound.bound
#print axioms SJT.Sound.step_cost
#print axioms SJT.Row.unique_label
#print axioms SJT.make_row
