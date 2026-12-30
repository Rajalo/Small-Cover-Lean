import SmallCover.Draft.OrientedMesh

/-! Single-plane interface for a transverse oriented mesh. Caps belong to boundary shells of the two results. No solid-component labels, chamber structure, voxel tables or graph edges are inputs to this operation. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

open Stars Grid Set
abbrev Blade := Fin 3 × ℤ
def plane (p : Blade) := {x : Space | x p.1 = (p.2:ℝ)}
def half (p : Blade) (upper : Bool) := {x : Space |
  if upper then (p.2:ℝ) < x p.1 else x p.1 < p.2}

structure Cut (D : Surface) (p : Blade) (ready : Prop) where
  get : Bool → Surface
  n : ℕ
  cap : Fin n → Set Space
  face : ∀ u, Fin n → (get u).Id
  shape : ready → ∀ u, (get u).material = D.material ∩ half p u
  cover : ready → ⋃ i, cap i = D.material ∩ plane p
  connected : ready → ∀ i, IsConnected (cap i)
  onShell : ready → ∀ u i, cap i ⊆ frontier ((get u).C.inn (face u i))
  time : ℕ
  space : ℕ

/-- The admissible class consists of oriented meshes in transverse grid
position, including domains with previously introduced flat caps. The two
halves use the same capping polygons, grouped by connected planar patch.
A coincident repeated cut is handled as a whole/empty split. -/
structure Cutter where
  ok : Surface → Prop
  cut : ∀ D p, Cut D p (ok D)
  c : ℕ
  valid : ∀ D, ok D → ∀ p u, ok ((cut D p).get u)
  size : ∀ D, ok D → ∀ p, let r := cut D p
    r.n ≤ 2^c * D.n ∧ (∀ u, (r.get u).n ≤ 2^c * D.n) ∧
      r.time ≤ 2^c * sortCost D.n ∧ r.space ≤ 2^c * D.n

abbrev Step := Blade × Bool
def keep (M : Set Space) : List Step → Set Space
  | [] => M
  | p::l => keep (M ∩ half p.1 p.2) l
namespace Cutter
variable (C : Cutter)
def trim (D : Surface) : List Step → Surface
  | [] => D
  | p::l => trim ((C.cut D p.1).get p.2) l
def time (D : Surface) : List Step → ℕ
  | [] => 0
  | p::l => (C.cut D p.1).time + time ((C.cut D p.1).get p.2) l
def space (D : Surface) : List Step → ℕ
  | [] => D.n
  | p::l => (C.cut D p.1).space + space ((C.cut D p.1).get p.2) l

variable (D : Surface) (l : List Step)
theorem trim_shape (h : C.ok D) : (C.trim D l).material = keep D.material l := by
  induction l generalizing D with
  | nil => rfl
  | cons p l ih => rw [trim,ih _ (C.valid D h _ _),Cut.shape _ h,keep]

theorem trim_valid (h : C.ok D) : C.ok (C.trim D l) := by
  induction l generalizing D with
  | nil => exact h
  | cons p l ih => exact ih _ (C.valid D h _ _)

theorem trim_size (h : C.ok D) : (C.trim D l).n ≤ 2^(C.c*l.length)*D.n := by
  induction l generalizing D with
  | nil => simp [trim]
  | cons p l ih =>
    rw [trim,List.length_cons,mul_add,mul_one,pow_add,mul_assoc]
    exact (ih _ (C.valid D h _ _)).trans (Nat.mul_le_mul_left _ ((C.size D h _).2.1 _))

theorem trim_append (r : List Step) : C.trim D (l++r) = C.trim (C.trim D l) r := by
  induction l generalizing D with
  | nil => rfl
  | cons p l ih => exact ih _

theorem time_last (p : Step) :
    C.time D (l++[p]) = C.time D l + (C.cut (C.trim D l) p.1).time := by
  induction l generalizing D with
  | nil => simp [time,trim]
  | cons a r ih => rw [List.cons_append,time,time,ih,trim,add_assoc]

theorem space_last (p : Step) :
    C.space D (l++[p]) ≤ C.space D l + (C.cut (C.trim D l) p.1).space +
      ((C.cut (C.trim D l) p.1).get p.2).n := by
  induction l generalizing D with
  | nil => simp only [List.nil_append,space,trim]; omega
  | cons a r ih =>
    rw [List.cons_append,space,space,trim]
    have := ih ((C.cut D a.1).get a.2)
    omega

def growth (C : Cutter) := 2^(C.c*7)
def factor (C : Cutter) := C.growth*(C.c*7+2)
theorem one_step (h : C.ok D) (hl : l.length ≤ 6) (p : Blade) :
    let m := C.trim D l
    let r := C.cut m p
    r.n ≤ C.growth * D.n ∧ (∀ u, (r.get u).n ≤ C.growth * D.n) ∧
      r.time ≤ C.factor * sortCost D.n ∧ r.space ≤ C.growth * D.n := by
  intro m r
  obtain ⟨a,b,d,e⟩ := C.size m (C.trim_valid D l h) p
  have z : 2^C.c*m.n ≤ C.growth*D.n := by
    apply (Nat.mul_le_mul_left _ (C.trim_size D l h)).trans
    rw [← mul_assoc,← pow_add,growth]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (by nlinarith only [Nat.mul_le_mul_left C.c hl]))
  have g : m.n ≤ 2^(C.c*7)*D.n^1 := by
    rw [pow_one]
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans z
  have v := lg_power (by decide : 1 ≤ 1) g
  refine ⟨a.trans z,fun u => (b u).trans z,d.trans ?_,e.trans z⟩
  unfold sortCost factor
  rw [← mul_assoc,mul_mul_mul_comm C.growth]
  exact Nat.mul_le_mul z v
end Cutter

end SmallCover.Draft.Clip
