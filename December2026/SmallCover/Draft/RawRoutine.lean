import SmallCover.Draft.RawTest
import SmallCover.Draft.RawGrouping

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip.Position.Raw
set_option maxHeartbeats 2000000

open Set Grid Events
open Filter Topology Stars
variable {M : Set Space} {L : List Facet} {f g : Facet}

structure Answer where
  triangles : List Facet
  time : ℕ
  memory : ℕ

/-- Only a two-sided transverse intersection reaches this primitive.
There is no shell or solid-component information in its input or output. -/
structure Routine where
  c : ℕ
  call : List Facet → Blade → Bool → Answer
  guarantee : ∀ {M L} (p : Blade) (u : Bool), Sheet M L → transverse M p →
    (M ∩ half p u).Nonempty → (M ∩ half p (!u)).Nonempty →
    let A := call L p u
    Trimmed M p u A.triangles ∧ A.triangles.length ≤ 2^c * L.length ∧
    A.time ≤ 2^c * sortCost L.length ∧ A.memory ≤ 2^c * L.length

namespace Routine
variable (T : Routine) {p : Blade} {u : Bool}
def process (L : List Facet) (p : Blade) (u : Bool) : Answer :=
  if found L p u then
    if found L p (!u) then T.call L p u else ⟨L,0,0⟩
  else ⟨[],0,0⟩

theorem process_spec (S : Sheet M L) (a : ordinary M p) (u : Bool) :
    let A := T.process L p u
    Sheet (M ∩ half p u) A.triangles ∧ A.triangles.length ≤ 2^T.c * L.length ∧
      A.time ≤ 2^T.c * sortCost L.length ∧ A.memory ≤ 2^T.c * L.length := by
  unfold process
  split
  · rename_i h
    split
    · rename_i k
      have g := crossing S a h k
      obtain ⟨e,w⟩ := T.guarantee p u S g ((active S p u).mp h) ((active S p (!u)).mp k)
      exact ⟨finish S g e,w⟩
    rename_i k
    have d := absent S k
    rw [Bool.not_not] at d
    rw [inter_eq_left.mpr d]
    exact ⟨S,Nat.le_mul_of_pos_left _ (by positivity),Nat.zero_le _,Nat.zero_le _⟩
  rename_i h
  have d := not_nonempty_iff_eq_empty.mp (mt (active S p u).mpr h)
  rw [d]
  exact ⟨empty,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩

variable (J : Separation) (D : Divergence)
def get (T : Routine) (J : Separation) (D : Divergence) (V : Surface) (p : Blade) (u : Bool) :=
  if h : canSlice V p then
    build J (T.process_spec (flatten h.1) h.2 u).1 D
  else V

theorem geometry {V : Surface} (h : canSlice V p) (u : Bool) :
    Embedded (T.get J D V p u) ∧
    (T.get J D V p u).material = V.material ∩ half p u ∧
    (T.get J D V p u).n = (T.process (faceList V) p u).triangles.length := by
  rw [get,dif_pos h]
  exact ⟨correct J D _,rfl,rfl⟩

def factor (k : ℕ) := 2^k*(k+2)
theorem sorted {m k n : ℕ} (a : m ≤ 2^k*n) :
    sortCost m ≤ factor k * sortCost n :=
  (Nat.mul_le_mul a (lg_power (c:=k) (p:=1) (b:=n) le_rfl
    (by simpa using a))).trans_eq (by unfold sortCost factor;ring)
theorem unit (k : ℕ) : 2^k ≤ factor k := Nat.le_mul_of_pos_right _ (by omega)
theorem sort_big (n : ℕ) : n ≤ sortCost n :=
  Nat.le_mul_of_pos_right _ (by unfold lg;omega)
def allowance (c : ℕ) := 2^c*factor 3 + 1024*(factor 3 + factor (c+3))
def charge (T : Routine) (V : Surface) (p : Blade) (u : Bool) :=
  let A := T.process (faceList V) p u
  A.time + 1024*(sortCost (faceList V).length + sortCost A.triangles.length)
def storage (T : Routine) (V : Surface) (p : Blade) (u : Bool) :=
  let A := T.process (faceList V) p u
  A.memory + 1024*((faceList V).length + A.triangles.length)

theorem cost {V : Surface} (h : canSlice V p) (u : Bool) :
    (T.get J D V p u).n ≤ 2^(allowance T.c)*V.n ∧
    T.charge V p u ≤ 2^(allowance T.c)*sortCost V.n ∧
    T.storage V p u ≤ 2^(allowance T.c)*V.n := by
  let m := (faceList V).length
  let r := T.process (faceList V) p u
  have a : m ≤ 2^3*V.n := h.1.size.trans (Nat.mul_le_mul_right _ (by decide))
  obtain ⟨_,l,t,w⟩ := T.process_spec (flatten h.1) h.2 u
  have b : r.triangles.length ≤ 2^(T.c+3)*V.n :=
    (l.trans (Nat.mul_le_mul_left _ a)).trans_eq (by rw [pow_add,mul_assoc])
  have f : allowance T.c ≤ 2^(allowance T.c) := (Nat.lt_two_pow_self).le
  have g := a.trans (Nat.mul_le_mul_right _ (unit 3))
  have z := b.trans (Nat.mul_le_mul_right _ (unit _))
  have c := Nat.mul_le_mul_right V.n f
  have d := Nat.mul_le_mul_right (sortCost V.n) f
  unfold allowance at c d
  rw [(T.geometry J D h u).2.2]
  refine ⟨l.trans ((Nat.mul_le_mul_left _ g).trans ?_),?_,?_⟩
  · rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans c
  · apply (Nat.add_le_add (t.trans (Nat.mul_le_mul_left _ (sorted a)))
      (Nat.mul_le_mul_left 1024 (Nat.add_le_add (sorted a) (sorted b)))).trans
    exact le_trans (le_of_eq (by ring)) d
  apply (Nat.add_le_add (w.trans (Nat.mul_le_mul_left _ g))
    (Nat.mul_le_mul_left 1024 (Nat.add_le_add g z))).trans
  exact le_trans (le_of_eq (by ring)) c

def clip : HalfClip where
  c := allowance T.c
  get := T.get J D
  time := T.charge
  spaceUsed := T.storage
  embedded _ _ h u := (T.geometry J D h u).1
  shape _ _ h u := (T.geometry J D h u).2.1
  cost _ _ h := T.cost J D h

end Routine
end SmallCover.Draft.Clip.Position.Raw
