import SJTCylinders
import SJTForest

/-!
# The limit of the finite frontiers

A path need satisfy only the stem constraints at each stage. The
strict budget constraints then follow, since every finite observation
lies in a later stem. Any chosen chain of children at successive
head visits yields a path, even if it starts away from the root.
-/
namespace SJT
open Set Topology Filter
open scoped Classical
namespace Forest
variable {G : Program} {g : ℕ → ℕ} (A : Forest G g)

def paths : Set Stream :=
  {a | ∀ s, ∃ i ≤ A.L s, Begins a (A.node s i).stem}

theorem equal_index (s i j) (hi : i ≤ A.L s) (hj : j ≤ A.L s) {a : Stream}
    (h : Begins a (A.node s i).stem) (h' : Begins a (A.node s j).stem) : i = j := by
  obtain ⟨w,h₁,h₂⟩ := h.common h'
  exact A.unique s i j hi hj w h₁ h₂

theorem realizes {a : Stream} (ha : a ∈ A.paths) (s i) (hi : i ≤ A.L s)
    (h : Begins a (A.node s i).stem) : Realizes a (A.node s i) := by
  refine ⟨⟨_,h⟩,fun d => ?_⟩
  obtain ⟨t,ht⟩ := A.long d
  obtain ⟨j,hj,begin'⟩ := ha (max s t)
  obtain ⟨l,hl,sub⟩ := A.ancestor (le_max_left _ _) hj
  have eq := A.equal_index s i l hi hl h (begin'.shorter (Condition.pref sub))
  subst l
  have hb := ht _ (le_max_right _ _) _ hj
  have le : initial a d <+: (A.node (max s t) j).stem := by
    rw [begin'.take d hb]
    exact List.take_prefix _ _
  exact (cost_mono le).trans_lt (Condition.strict sub)

theorem cost_bound {a : Stream} (ha : a ∈ A.paths) (d) : cost (initial a d) ≤ 1 := by
  obtain ⟨j,hj,p⟩ := ha 0
  have h := (A.realizes ha 0 j hj p).2 d
  simpa [node,A.start,root,Condition.cap,cost] using h.le

/-- Head visits indexed by n. After choosing position i at stage t+1,
the next visit is exactly at t+1+i. -/
def visits (s : ℕ) (q : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => s
  | n+1 => visits s q n + 1 + q n (visits s q n)

theorem later (s : ℕ) (q : ℕ → ℕ → ℕ) : StrictMono (visits s q) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [visits]
  omega

theorem selected (s : ℕ) (q : ℕ → ℕ → ℕ)
    (hq : ∀ n t, A.L t ≤ q n t ∧ q n t ≤ A.L (t+1)) :
    ∃ a ∈ A.paths, Begins a (A.node s 0).stem ∧
      ∀ n, Begins a (A.node (visits s q n+1) (q n (visits s q n))).stem := by
  let t := visits s q
  let c (n) := A.node (t n) 0
  have sub (n) : c (n+1) ≤ A.node (t n+1) (q n (t n)) :=
    A.reaches_head _ _ (hq n _).2
  have prev (n) : A.node (t n+1) (q n (t n)) ≤ c n := by
    have h := A.previous (hq n (t n)).2
    rwa [parent, if_neg (not_lt.mpr (hq n _).1)] at h
  have mono : Antitone c := antitone_nat_of_succ_le fun n => (sub n).trans (prev n)
  have len : StrictMono (fun n => (c n).stem.length) := by
    apply strictMono_nat_of_lt_succ
    exact fun n => lt_of_lt_of_le ((A.step (t n)).proper _ (hq n _).1 (hq n _).2)
      (Condition.pref (sub n)).length_le
  obtain ⟨a,ha⟩ := fuse (fun n => (c n).stem) (fun _ _ le => Condition.pref (mono le)) len.id_le
  refine ⟨a,?_,ha 0,fun n => (ha (n+1)).shorter (Condition.pref (sub n))⟩
  intro j
  obtain ⟨i,hi,h⟩ := A.ancestor ((later s q).id_le j) (Nat.zero_le _)
  exact ⟨i,hi,(ha j).shorter (Condition.pref h)⟩

theorem live (s i) (hi : i ≤ A.L s) :
    ∃ a ∈ A.paths, Begins a (A.node s i).stem := by
  obtain ⟨a,ha,h,_⟩ := A.selected (s+i) (fun _ t => A.L t)
    (fun _ t => ⟨le_rfl,(A.inc (Nat.lt_succ_self t)).le⟩)
  exact ⟨a,ha,h.shorter (Condition.pref (A.reaches_head s i hi))⟩

theorem nonempty : A.paths.Nonempty := by
  obtain ⟨a,ha,_⟩ := A.live 0 0 (Nat.zero_le _)
  exact ⟨a,ha⟩

/-- Once the shortest stem is long enough, the finite frontier
determines the entire level of the pruned tree. -/
theorem read_level (s d) (h : ∀ i ≤ A.L s, d ≤ (A.node s i).stem.length) (w : Word) :
    (∃ a ∈ A.paths, initial a d = w) ↔ ∃ i ≤ A.L s, (A.node s i).stem.take d = w := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨i,hi,b⟩ := ha s
    exact ⟨i,hi,(b.take _ (h _ hi)).symm⟩
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨a,ha,b⟩ := A.live s i hi
    exact ⟨a,ha,b.take _ (h _ hi)⟩

end Forest
end SJT

#print axioms SJT.Forest.equal_index
#print axioms SJT.Forest.realizes
#print axioms SJT.Forest.cost_bound
#print axioms SJT.Forest.later
#print axioms SJT.Forest.selected
#print axioms SJT.Forest.live
#print axioms SJT.Forest.nonempty
#print axioms SJT.Forest.read_level
