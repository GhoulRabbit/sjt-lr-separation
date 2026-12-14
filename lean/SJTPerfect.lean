import SJTPaths

/-!
# Compactness, perfectness and recurrence of colored marks
-/
namespace SJT
open Set Filter Topology
open scoped Classical ENNReal
namespace Forest
variable {G : Program} {g : ℕ → ℕ} (A : Forest G g)

theorem closed : IsClosed A.paths := by
  have eq : A.paths = ⋂ s, ⋃ i ∈ Finset.range (A.L s+1),
      {a : Stream | Begins a (A.node s i).stem} := by
    ext x
    simp [paths, Nat.lt_succ_iff]
  rw [eq]
  apply isClosed_iInter
  intro s
  apply isClosed_biUnion_finset
  intro i _
  exact (cylinder_clopen _ _).isClosed

theorem compact : IsCompact A.paths := by
  have finite (i : ℕ) : (Set.image (fun x : Stream => x i) A.paths).Finite := by
    obtain ⟨s,hs⟩ := A.long (i+1)
    let t := fun j : ℕ => (A.node s j).stem[i]?
    apply Set.Finite.subset (((Finset.range (A.L s+1)).finite_toSet).image
      (fun j => (t j).getD (0,0)))
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨j,hj,h⟩ := hx s
    have lt : i < (A.node s j).stem.length := hs s le_rfl j hj
    refine ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), ?_⟩
    simp [t, List.getElem?_eq_getElem lt, h.get i lt]
  have comp := isCompact_pi_infinite (fun i => (finite i).isCompact)
  exact comp.of_isClosed_subset A.closed (fun x hx i => ⟨x,hx,rfl⟩)

theorem subcone (a : Stream) (ha : a ∈ A.paths) (U : Set Stream)
    (hu : U ∈ 𝓝 a) (l n : ℕ) :
    ∃ s ≥ l, n ≤ (A.node s 0).stem.length ∧ ∀ b, Begins b (A.node s 0).stem → b ∈ U := by
  obtain ⟨d, hd⟩ := cylinder_basis hu
  obtain ⟨t,ht⟩ := A.long (max d n)
  let u := max l t
  obtain ⟨i,hi,hb⟩ := ha u
  have length := ht u (le_max_right _ _) i hi
  refine ⟨u+i,(le_max_left _ _).trans (Nat.le_add_right _ _),?_,?_⟩
  · exact ((le_max_right _ _).trans length).trans (Condition.pref (A.reaches_head _ _ hi)).length_le
  · intro b e
    have be := e.shorter (Condition.pref (A.reaches_head _ _ hi))
    exact hd b (be.agree hb d ((le_max_left _ _).trans length))

theorem perfect : Perfect A.paths := by
  refine ⟨A.closed,preperfect_iff_nhds.mpr ?_⟩
  intro a ha U hu
  obtain ⟨s,_,_,h⟩ := A.subcone a ha U hu 0 0
  have find (i : ℕ) (li : A.L s ≤ i) (hi : i ≤ A.L (s+1)) :
      ∃ b ∈ U ∩ A.paths, Begins b (A.node (s+1) i).stem := by
    obtain ⟨b,hb,be⟩ := A.live _ _ hi
    have sub := A.previous hi
    rw [parent,if_neg (not_lt.mpr li)] at sub
    exact ⟨b,⟨h b (be.shorter (Condition.pref sub)),hb⟩,be⟩
  have lt := A.inc (Nat.lt_succ_self s)
  obtain ⟨x,hx,bx⟩ := find _ le_rfl lt.le
  obtain ⟨y,hy,by'⟩ := find _ lt.le le_rfl
  by_cases eq : x = a
  · subst x
    refine ⟨y,hy,?_⟩
    rintro rfl
    exact lt.ne (A.equal_index _ _ _ lt.le le_rfl bx by')
  · exact ⟨x,hx,eq⟩

def marks (s : ℕ) := (A.report s).colors

theorem recurs : Recurs (fun x : A.paths => x.val) A.marks := by
  intro U hu ne l n
  obtain ⟨V,vopen,eq⟩ := isOpen_induced_iff.mp hu
  obtain ⟨x,hx⟩ := ne
  have mem : x.val ∈ V := show x ∈ Subtype.val ⁻¹' V from eq.symm ▸ hx
  obtain ⟨s,late',len,h⟩ := A.subcone x.val x.property V (vopen.mem_nhds mem) l n
  refine ⟨s,late',?_⟩
  intro w hw
  obtain ⟨longer,i,li,hi,sub⟩ := (A.step s).marked false w hw
  obtain ⟨a,ha,be⟩ := A.live _ _ hi
  change A.L s ≤ i at li
  have pre := A.previous hi
  rw [parent, if_neg (not_lt.mpr li)] at pre
  have inn := h a (be.shorter (Condition.pref pre))
  refine ⟨⟨a,ha⟩, ?_, w.length-1, ?_, ?_⟩
  · rw [← eq]
    exact inn
  · have lt : n < w.length := len.trans_lt longer
    omega
  · change initial a (w.length-1+1) = w
    rw [Nat.sub_add_cancel (Nat.zero_lt_of_lt longer)]
    exact be.shorter sub

theorem small (s b) :
    fair widthOf (avoid A.marks s b) ≤ (2:ℝ≥0∞)⁻¹ ^ (s+2) := (A.step s).small b

theorem path_cylinders (i w) : IsOpen {a : A.paths | atRecord a.val i = w} :=
  (cylinder_clopen _ _).isOpen.preimage continuous_subtype_val

end Forest
end SJT

#print axioms SJT.Forest.closed
#print axioms SJT.Forest.compact
#print axioms SJT.Forest.subcone
#print axioms SJT.Forest.perfect
#print axioms SJT.Forest.recurs
#print axioms SJT.Forest.small
#print axioms SJT.Forest.path_cylinders
