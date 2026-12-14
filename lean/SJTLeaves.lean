import SJTSpine

/-!
# Incompatible marked exits and exact arithmetic for the expansion

An address is either a step, color and number, or the very last
continuation. Intermediate continuations do not count as leaves.
-/
namespace SJT
open Finset
open scoped Classical

variable {P Q V : Type} [Preorder P] {r n m : ℕ}

abbrev Address (n r : ℕ) := Option (Fin n × Bool × Fin r)

def indexOf (hn : 0 < n) : Address n r → Fin n
  | none => ⟨n-1, by omega⟩
  | some (i, _, _) => i

def armOf : Address n r → Arm r
  | none => none
  | some (_, b, j) => some (b, j)

theorem address_inj (hn : 0 < n) (x y : Address n r)
    (hi : indexOf hn x = indexOf hn y) (ha : armOf x = armOf y) : x = y := by
  cases x <;> cases y <;> simp_all [armOf, indexOf]
  exact Prod.ext hi ha

theorem early_side (hn : 0 < n) (x : Address n r) (j : Fin n)
    (h : indexOf hn x < j) : armOf x ≠ none := by
  cases x with
  | none =>
    have hf : n-1 < j.val := h
    omega
  | some u => simp [armOf]

noncomputable def keptSet (t : Table Q V n r) (D : Finset Q) : Finset (Address n r) :=
  insertNone ((good t D) ×ˢ (univ : Finset (Bool × Fin r)))

theorem keptSet_bound (t : Table Q V n r) (D : Finset Q) :
    (keptSet t D).card ≤ 1 + n * (2*r) := by
  rw [keptSet, card_insertNone, card_product, card_univ, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin, Nat.add_comm 1]
  have h := card_le_card (subset_univ (good t D))
  rw [card_fin] at h
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _

theorem keptSet_kept (t : Table Q V n r) (D : Finset Q) (hn : 0 < n) (x : Address n r)
    (hx : x ∈ keptSet t D) : Kept t D (indexOf hn x) (armOf x) := by
  cases x with
  | none => exact Or.inl rfl
  | some u => exact Or.inr (mem_product.mp (some_mem_insertNone.mp hx)).1

def colored (b : Bool) (x : Fin n × Fin r) : Address n r := some (x.1, b, x.2)

theorem colored_inj (b : Bool) :
    Function.Injective (colored (n := n) (r := r) b) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ h
  simpa [colored] using h

theorem colored_mem (t : Table Q V n r) (D : Finset Q) {x : Fin n × Fin r}
    (hx : x ∈ exits t D) (b : Bool) : colored b x ∈ keptSet t D :=
  some_mem_insertNone.mpr (mem_product.mpr ⟨(mem_product.mp hx).1, mem_univ _⟩)

def leafAt (hn : 0 < n) (f : Fin n → Row Q V r) (x : Address n r) :=
  ((f (indexOf hn x)).report (armOf x)).leaf

def markAt (hn : 0 < n) (f : Fin n → Row Q V r) (m : ℕ) (x : Address n r) :=
  (f (indexOf hn x)).mark m (armOf x)

variable {F : Machine P Q V} {s : Word} {p : P} {f : Fin n → Row Q V r}

theorem Spine.new_mark (h : Spine F s p m f) (hn : 0 < n) (x : Address n r) :
    s <+: markAt hn f m x ∧ s.length < (markAt hn f m x).length ∧
    markAt hn f m x <+: (leafAt hn f x).stem ∧
    ∃ u z, markAt hn f m x = marked u m z := by
  refine ⟨(h.start _).trans (List.prefix_append _ _), ?_,
    (h.rows _).mark_pref _, _, _, rfl⟩
  simp only [markAt, Row.mark, marked, List.length_append, List.length_cons, List.length_nil]
  exact Nat.lt_succ_of_le (h.start _).length_le

theorem Spine.earlier (h : Spine F s p m f) (hn : 0 < n) (x y : Address n r) (u : Word)
    (lt : indexOf hn x < indexOf hn y)
    (hx : markAt hn f m x <+: u) (hy : markAt hn f m y <+: u) : False := by
  have h₂ : (f (indexOf hn y)).base <+: u := (List.prefix_append _ _).trans hy
  have h₁ := (((h.rows _).mark_pref none).trans (h.linked _ _ lt)).trans h₂
  exact early_side hn x _ lt (Row.unique_label _ hx h₁)

theorem Spine.incompatible (h : Spine F s p m f) (hn : 0 < n) (x y : Address n r)
    (u : Word) (hx : markAt hn f m x <+: u) (hy : markAt hn f m y <+: u) : x = y := by
  rcases lt_trichotomy (indexOf hn x) (indexOf hn y) with lt | eq | gt
  · exact (h.earlier hn x y u lt hx hy).elim
  · apply address_inj _ _ _ eq
    unfold markAt at hx hy
    rw [eq] at hx
    exact Row.unique_label _ hx hy
  · exact (h.earlier hn y x u gt hy hx).elim

noncomputable def colorMarks (hn : 0 < n) (f : Fin n → Row Q V r)
    (m : ℕ) (D : Finset Q) (b : Bool) : Finset Word :=
  (exits (results f) D).image (fun x => markAt hn f m (colored b x))

theorem Spine.cross_color (h : Spine F s p m f) (hn : 0 < n) (D : Finset Q)
    {b c : Bool} (w : Word) (hb : w ∈ colorMarks hn f m D b)
    (hc : w ∈ colorMarks hn f m D c) : b = c := by
  obtain ⟨x, _, hx⟩ := mem_image.mp hb
  obtain ⟨y, _, hy⟩ := mem_image.mp hc
  have eq := h.incompatible hn (colored b x) (colored c y) w
    (List.prefix_iff_eq_take.mpr (by simp [hx])) (List.prefix_iff_eq_take.mpr (by simp [hy]))
  exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj eq)).2).1

theorem Spine.color_weight (h : Spine F s p m f) (hn : 0 < n) (D : Finset Q)
    (tight : 2 * D.card ≤ n) (b : Bool) :
    (r : ℚ) * (n * (2 * fee m)) / 4 ≤ (colorMarks hn f m D b).card * fee m := by
  have inj : Function.Injective (fun x : Fin n × Fin r => markAt hn f m (colored b x)) := by
    intro x y hxy
    apply colored_inj b
    refine h.incompatible hn _ _ _ List.prefix_rfl ?_
    change markAt hn f m (colored b x) = markAt hn f m (colored b y) at hxy
    rw [hxy]
  rw [colorMarks, card_image_of_injective _ inj]
  have hh := (exit_bound (results f) D tight).1
  have hx : (n : ℚ)*r ≤ 2*(exits (results f) D).card := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℚ)).mpr hh
  linarith only [mul_le_mul_of_nonneg_right hx (fee_pos m).le]

end SJT

#print axioms SJT.address_inj
#print axioms SJT.early_side
#print axioms SJT.keptSet_bound
#print axioms SJT.keptSet_kept
#print axioms SJT.colored_inj
#print axioms SJT.colored_mem
#print axioms SJT.Spine.new_mark
#print axioms SJT.Spine.earlier
#print axioms SJT.Spine.incompatible
#print axioms SJT.Spine.cross_color
#print axioms SJT.Spine.color_weight
