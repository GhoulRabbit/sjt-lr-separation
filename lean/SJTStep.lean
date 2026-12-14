import SJTQueues

/-!
# From an expansion to the next frontier

The provisional last index is L+2Nr. The actual last index counts
only retained children. This distinction determines which lists are
stored in the common table.
-/
namespace SJT
open Function Finset
open scoped Classical ENNReal

theorem dyadic_subcondition (x : Condition) :
    ∃ y ≤ x, y.stem = x.stem ∧ ∃ a : ℕ, y.budget = 1/(2:ℚ)^a := by
  obtain ⟨a,ha⟩ := exists_nat_gt (1/x.budget)
  have h : 1/x.budget < (2:ℚ)^a :=
    ha.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := a)))
  have l : 1/(2:ℚ)^a < x.budget := (div_lt_iff₀ (by positivity : 0 < (2:ℚ)^a)).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ x.pos).mp h)
  refine ⟨⟨x.stem,1/(2:ℚ)^a,by positivity⟩, ⟨List.prefix_rfl, ?_⟩, rfl, a, rfl⟩
  change cost x.stem + 1/(2:ℚ)^a ≤ cost x.stem + x.budget
  exact add_le_add le_rfl l.le

theorem nonempty_marks {P Q V : Type} [Preorder P] {x : Condition} {p : P}
    {m n r : ℕ} {D : Finset Q} {G : Machine P Q V} {E : Expansion Q V n r}
    (ok : Correct G x p m D E) (hr : 0 < r) (b : Bool) : (E.colors b).Nonempty := by
  have pos : 0 < ((E.colors b).card : ℚ) * fee m :=
    lt_of_lt_of_le (div_pos (mul_pos (by exact_mod_cast hr) x.pos) (by norm_num)) (ok.mass b)
  by_contra empty
  rw [not_nonempty_iff_eq_empty.mp empty, card_empty, Nat.cast_zero, zero_mul] at pos
  exact (lt_irrefl _ pos)

theorem at_least_two {P Q V : Type} [Preorder P] {x : Condition} {p : P}
    {m n r : ℕ} {D : Finset Q} {G : Machine P Q V} {E : Expansion Q V n r}
    (ok : Correct G x p m D E) (hr : 0 < r) : 1 < Fintype.card ↥E.ids := by
  obtain ⟨w,hw⟩ := nonempty_marks ok hr false
  obtain ⟨z,hz,hne,_⟩ := ok.realized _ _ hw
  rw [Fintype.card_coe, one_lt_card]
  exact ⟨z,hz,none,ok.terminal,hne⟩

theorem step_exists (G : Program) (g : ℕ → ℕ) (hg : Escapes g) (s : ℕ) (F : Frontier) :
    ∃ T H, Step G g s F T H := by
  obtain ⟨x, hx, stem, a, hb⟩ := dyadic_subcondition (F.node 0)
  let p : Fin F.last → Condition := fun i => F.node (i.val+1)
  obtain ⟨r,n,m,hr,_,_,ex⟩ := expansion_with_tests (Fin F.last) ℕ (Tuples F.last) x p g hg a s hb
  obtain ⟨B, band⟩ := finite_band g hg (M F.last) (M (F.last + n*(2*r)))
  obtain ⟨t, ht, E, ok, mass, small, short, cover⟩ :=
    ex B (fun e he => ((band e).mp he).1) (G.asQuery B F.last)
  letI : Nonempty ↥E.ids := ⟨⟨none,ok.terminal⟩⟩
  let leaf : ↥E.ids → Condition := fun z => E.leaf z.val
  let T := appendQueue t leaf
  let H : Sheet := ⟨E.colors, fun e => if h : e ∈ B then lists E ⟨e,h⟩ else ∅⟩
  have len : T.last = F.last + Fintype.card ↥E.ids - 1 := rfl
  have growth : F.last < T.last := by have := at_least_two ok hr; omega
  have limit : T.last ≤ F.last + n*(2*r) := by
    have le : Fintype.card ↥E.ids ≤ 1 + n*(2*r) := by simpa using ok.bound
    omega
  have inside (e : ℕ) (he : M F.last ≤ g e) (top : g e < M T.last) : e ∈ B :=
    (band e).mpr ⟨he,top.trans_le (more_tuples.monotone limit)⟩
  have read (e) (he : e ∈ B) : H.lists e = lists E ⟨e,he⟩ := dif_pos he
  refine ⟨T,H,growth,?_,?_,?_,?_,nonempty_marks ok hr,?_,?_,small,?_,?_⟩
  · intro i _
    change (appendQueue t leaf).node i ≤ F.node (parent F.last i)
    by_cases h : i < F.last
    · simpa [appendQueue, parent, h, p] using ht ⟨i,h⟩
    · rw [append_node _ _ _ (le_of_not_gt h), parent, if_neg h]
      exact (ok.refines _ (address ↥E.ids F.last i).property).trans hx
  · intro i li _
    change (F.node 0).stem.length < ((appendQueue t leaf).node i).stem.length
    rw [append_node _ _ _ li, ← stem]
    have mark := ok.marked_leaf _ (address ↥E.ids F.last i).property
    exact mark.2.1.trans_le mark.2.2.1.length_le
  · intro i j li hi lj hj w wi wj
    apply address_injective t leaf i j li hi lj hj
    unfold T at wi wj
    rw [append_node _ _ _ li] at wi
    rw [append_node _ _ _ lj] at wj
    apply Subtype.ext
    have a₁ := (address ↥E.ids F.last i).property
    have a₂ := (address ↥E.ids F.last j).property
    exact ok.separated a₁ a₂ ((ok.marked_leaf _ a₁).2.2.1.trans wi) wj
  · intro b w hw
    obtain ⟨z,hz,_,rfl⟩ := ok.realized b w hw
    have mark := ok.marked_leaf z hz
    obtain ⟨i,li,hi,eq⟩ := address_exists t leaf ⟨z,hz⟩
    refine ⟨by rw [← stem]; exact mark.2.1, i, li, hi, ?_⟩
    unfold T
    rw [eq]
    exact mark.2.2.1
  · intro b c w v hw hv u hu h'
    obtain ⟨z,hz,_,rfl⟩ := ok.realized b w hw
    obtain ⟨a',ha,_,rfl⟩ := ok.realized c v hv
    have ze := ok.unique z a' u hz ha hu h'
    subst a'
    exact ⟨rfl,ok.separate b c _ hw hv⟩
  · intro b
    refine (mass b).trans ?_
    have eq : (∑ w ∈ H.colors b, (1:ℚ)/2^(widthOf w)) = ∑ _ ∈ E.colors b, fee m := by
      apply Finset.sum_congr rfl
      intro w hw
      obtain ⟨z,hz,_,rfl⟩ := ok.realized b w hw
      obtain ⟨u,l,hw'⟩ := (ok.marked_leaf z hz).2.2.2
      rw [hw', width_marked]; rfl
    rw [eq, sum_const, nsmul_eq_mul]
  · intro e he top
    rw [read e (inside e he top)]
    exact short _
  · intro k X u _ rX inj e he top v hv
    have inB := inside e he top
    rw [read e inB]
    obtain ⟨z,f,eq⟩ := lift_tuple t leaf u inj
    obtain ⟨Y,Z,q,hy,hz,run⟩ := simulated (G := G) (B := B) (e := ⟨e,inB⟩) hv f (leaf z) t
      (fun i => by rw [eq]; exact rX i)
    exact cover z.val z.property Y Z hy hz _ q v run

end SJT

#print axioms SJT.dyadic_subcondition
#print axioms SJT.nonempty_marks
#print axioms SJT.at_least_two
#print axioms SJT.step_exists
