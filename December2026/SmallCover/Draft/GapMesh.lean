import SmallCover.Draft.PolyJobs
import SmallCover.Draft.CopyCover

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars.Transfer
set_option maxHeartbeats 2000000

open Set Grid Events

open Fans
variable {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    {A : Finset Class} (H : E → Class → V) {e : ℚ} {B r : ℕ}

/-- One occurrence per edge and part. Isolated vertices do not occur. -/
def listed (A : Finset Class) (E : Type) [Fintype E] : List (Wire E A) :=
  wireList Finset.univ.toList Finset.univ.toList
theorem listed_all (A : Finset Class) (E : Type) [Fintype E] (i) :
    i ∈ listed A E := wireList_mem (by simp) (by simp) i
def lengthFor (n r k : ℕ) := r*n + r*n*k*12
omit [DecidableEq E] in
theorem list_size (r : ℕ) (A : Finset Class) :
    (listed A (Fin r × E)).length = lengthFor (Fintype.card E) r A.card := by
  rw [listed,wireList_length]
  simp [lengthFor]

def table (H : E → Class → V) (A : Finset Class) (e : ℚ) (r B : ℕ) :=
  triangulate (many r H) (listed A (Fin r × E)) e B
def solid (H : E → Class → V) (A : Finset Class) (e : ℚ) (r : ℕ) :=
  bodyUnion (many r H) (listed A (Fin r × E)) e

structure Domain (L : List Triple) (P : Set Space) : Prop where
  exact_mesh : Complex3.MeshOf L P
  triangulated : Triangulated L.get (charts '' P)
  compact : IsCompact P
  surface : SpherePatches P
  connected : IsConnected (interior P)
  fits : ∃ o, P ⊆ Cube o 2
  linear : LinearRegion P

variable [Nonempty E]
theorem valid (ok : RangeOK A (e:ℝ)) (ne : A.Nonempty) (sz : RatBits e B) (p : 0 < r) :
    Domain (table H A e r B).val (solid H A e r) := by
  letI : NeZero r := ⟨p.ne'⟩
  have a := listed_all A (Fin r × E)
  obtain ⟨m,g,_⟩ := thickening (many r H) a ok ne sz
  obtain ⟨cp,s,c,_,b,_⟩ := tube_geometry (many r H) a ok ne
  exact ⟨m,g,cp,s,c,⟨_,b⟩,⟨_,inferInstance,_,(union_exact (many r H) a ok).signs⟩⟩

omit [Nonempty E] in
theorem both (ok : RangeOK A (e:ℝ)) (ne : A.Nonempty) (p : 0 < r) :
    let P := solid H A e r
    (∀ q, PolyJobs P (1+e) q → budgetVC H A (q/r)) ∧
    (∀ n, budgetVC H A n → PolyJobs P 1 (r*n+3*A.card)) := by
  letI : NeZero r := ⟨p.ne'⟩
  let W := listed A (Fin r × E)
  letI := listTags (roster (many r H) W)
  have a := listed_all A (Fin r × E)
  let R := realizationOf (many r H) ok
  have eq : solid H A e r = R.solid := emitted_solid (many r H) a ok
  have d : LinearRegion (solid H A e r) :=
    ⟨_,inferInstance,_,(union_exact (many r H) a ok).signs⟩
  intro P
  constructor
  · intro q h
    have m := (same_budget d _ _).mpr h
    rw [eq] at m
    exact copy_down p ((global_optimum R ok ne q).1 m)
  intro n h
  apply (same_budget d _ _).mp
  rw [eq]
  exact (global_optimum R ok ne (r*n)).2.2 (copy_up r h)

def target (α ε : ℝ) (P : Set Space) (q : ℕ) :=
  PolyJobs P (1+ε) q ∧ ∀ n, PolyJobs P 1 n → (q:ℝ) ≤ α*n
def source (β : ℝ) (H : E → Class → V) (A : Finset Class) (v : ℕ) :=
  budgetVC H A v ∧ ∀ n, budgetVC H A n → (v:ℝ) < β*n

theorem value_transfer {α β : ℝ} (ok : RangeOK A (e:ℝ)) (ne : A.Nonempty)
    (p : 0 < r) (gap : ∀ q n : ℕ, 1 ≤ n → (q:ℝ) ≤ α*((r*n+3*A.card:ℕ):ℝ) →
      ((q/r:ℕ):ℝ) < β*n) (q : ℕ) (u : target α e (solid H A e r) q) :
    source β H A (q/r) := by
  obtain ⟨f,g⟩ := both H ok ne p
  exact ⟨f q u.1,fun n h => gap q n (cost_pos h) (u.2 _ (g n h))⟩

end SmallCover.Draft.Stars.Transfer

