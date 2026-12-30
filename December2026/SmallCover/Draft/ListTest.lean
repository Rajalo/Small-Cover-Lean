import SmallCover.Draft.Listing

/-! Enumerate the integer grid skeleton and add exactly one square
for each forbidden cell. Each edge and vertex is included whether or
not any forbidden tile is incident to it. -/
namespace SmallCover.Draft.Mesh
open Set
set_option maxHeartbeats 1100000

def cornersOf (r : Rect) :=
  ints r.1.1 (r.2.1+1) ×ˢ ints r.1.2 (r.2.2+1)

def flatFaces (r : Rect) : List Rect :=
  (cornersOf r ×ˢ cornersOf r).filter fun e =>
    decide (e.1.1 ≤ e.2.1 ∧ e.1.2 ≤ e.2.2 ∧ (e.1.1 = e.2.1 ∨ e.1.2 = e.2.2))

theorem flat_mem {e r : Rect} :
    e ∈ flatFaces r ↔ valid e ∧ withinBox e r ∧ (e.1.1 = e.2.1 ∨ e.1.2 = e.2.2) := by
  rcases e with ⟨⟨l,b⟩,⟨u,t⟩⟩
  simp only [flatFaces,List.mem_filter,List.mem_product,cornersOf,ints_mem,decide_eq_true_eq,
    valid,withinBox]
  omega

def fillList (m a b : ℤ) (ok : ℤ → ℤ → Prop) [DecidableRel ok] :=
  let idx := ints 1 (m+1)
  ((idx ×ˢ idx).filter fun z => decide (¬ok z.1 z.2)).map fun z =>
    tile (pt m (a+5,b+4) (-z.2) (-z.1))

theorem fill_mem {e : Rect} {m a b : ℤ} {ok : ℤ → ℤ → Prop} [DecidableRel ok] :
    e ∈ fillList m a b ok ↔ ∃ z ∈ demands m a b ok, tile z = e := by
  simp only [fillList,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i,j⟩,⟨g,neg⟩,rfl⟩
    rw [List.mem_product,ints_mem,ints_mem] at g
    exact ⟨_,⟨i,j,by omega,by omega,by omega,by omega,neg,rfl⟩,rfl⟩
  · rintro ⟨_,⟨i,j,h1,h2,h3,h4,neg,rfl⟩,rfl⟩
    refine ⟨(i,j),⟨?_,neg⟩,rfl⟩
    rw [List.mem_product,ints_mem,ints_mem]
    omega

theorem cell_rigidity {e : Rect} {z : Addr} (v : valid e)
    (w : withinBox e (tile z)) (x : e.1.1 ≠ e.2.1) (y : e.1.2 ≠ e.2.2) : tile z = e := by
  simp only [valid,withinBox,tile] at v w
  apply Prod.ext <;> apply Prod.ext <;> simp only [tile] <;> omega

def listTest (m a b : ℤ) (ok : ℤ → ℤ → Prop) [DecidableRel ok] :
    Listing (testerMesh m a b ok) :=
  ⟨flatFaces (window m a b) ++ fillList m a b ok,by
    intro e
    rw [List.mem_append,flat_mem,fill_mem]
    constructor
    · rintro (⟨v,w,h|h⟩|⟨_,⟨i,j,h1,h2,h3,h4,bad,rfl⟩,rfl⟩)
      · exact ⟨v,w,.inl h⟩
      · exact ⟨v,w,.inr (.inl h)⟩
      · refine ⟨by simp [valid,tile],?_,.inr (.inr ⟨_,⟨i,j,h1,h2,h3,h4,bad,rfl⟩,by simp [withinBox]⟩)⟩
        simp only [window,withinBox,tile,pt]
        omega
    · rintro ⟨v,w,h⟩
      by_cases hx : e.1.1 = e.2.1
      · exact .inl ⟨v,w,.inl hx⟩
      by_cases hy : e.1.2 = e.2.2
      · exact .inl ⟨v,w,.inr hy⟩
      obtain ⟨z,hz,g⟩ := (h.resolve_left hx).resolve_left hy
      exact .inr ⟨z,hz,cell_rigidity v g hx hy⟩⟩

def listBranch (m a b : ℤ) (s : Bank) : Listing (branch m a b s) :=
  listArm m (testerBlock a b s) (socket m a b s)

def listGlued (m a b : ℤ) (ok : ℤ → ℤ → Prop) [DecidableRel ok] :
    Listing (glued m a b ok) :=
  let arms := (((listBranch m a b .south).add (listBranch m a b .east)).add
    (listBranch m a b .west)).add (listBranch m a b .north)
  let u := (listTest m a b ok).add arms
  ⟨u.data,fun e => by rw [glued,four_banks]; exact u.spec e⟩

end SmallCover.Draft.Mesh
