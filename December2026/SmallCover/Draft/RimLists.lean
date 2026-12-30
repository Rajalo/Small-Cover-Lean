import SmallCover.Draft.RimSimple

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Rim
set_option maxHeartbeats 2200000

open Set Bars Filter Topology
variable {F : List Rect} {i j : ℤ} {p : Plane}

variable {C : ℤ} (A : Grid F C) (x y : Point F C)

/-! Concrete cycle lists. Every entry stores both ends of its oriented
edge. Within a list the second endpoint is the first of the next item,
including the last-to-first pair. -/

def board (F : List Rect) (C : ℤ) : List Addr :=
  let a := ints (-C) (C+1)
  (a ×ˢ a).filter fun t => decide (links (filled F) t ≠ [])

theorem board_mem (u : Addr) : u ∈ board F C ↔ u ∈ nodes F C := by
  rcases u with ⟨a,b⟩
  simp only [board,nodes,List.mem_filter,List.mem_product,ints_mem,decide_eq_true_eq,
    Finset.mem_filter,Finset.mem_product,Finset.mem_Icc]
  simp only [Int.lt_add_one_iff]

theorem board_nodup : (board F C).Nodup := by
  have a : (ints (-C) (C+1)).Nodup := by
    unfold ints
    apply List.Nodup.map _ List.nodup_range
    intro u v h
    simpa using h
  exact (a.product a).filter _

def allNodes (F : List Rect) (C : ℤ) : List (Point F C) :=
  (board F C).attach.map fun t => ⟨t.val,(board_mem _).mp t.property⟩

def starts : List (Point F C) := (allNodes F C).filter fun v => decide (first A v)

theorem starts_set : (starts A).toFinset = leaders A := by
  ext z
  have h : z ∈ allNodes F C :=
    List.mem_map.mpr ⟨⟨z.val,(board_mem _).mpr z.property⟩,List.mem_attach ..,rfl⟩
  simp [starts,leaders,h]

theorem starts_length : (starts A).length = (leaders A).card := by
  rw [← starts_set]
  symm
  apply List.toFinset_card_of_nodup
  apply List.Nodup.filter
  apply List.Nodup.map _ board_nodup.attach
  exact fun _ _ h => Subtype.ext (congrArg (fun v : Point F C => v.val) h)

def dart : Rect := (x.val,(cycles A x).val)
def ringList := (walk A x).map (dart A)
def emit := (starts A).map (ringList A)

theorem rings : (emit A).length = (leaders A).card := by
  rw [emit,List.length_map,starts_length]

theorem emitted (L : List Rect) :
    L ∈ emit A ↔ ∃ t ∈ leaders A, ringList A t = L := by
  simp [emit,← starts_set]

theorem dart_list (e : Rect) :
    e ∈ ringList A x ↔ ∃ t : Point F C, (cycles A).SameCycle x t ∧ dart A t = e := by
  simp [ringList,in_walk]

theorem trace_iff (e : Rect) :
    (∃ L ∈ emit A, e ∈ L) ↔ ∃ t : Point F C, dart A t = e := by
  constructor
  · rintro ⟨L,m,g⟩
    obtain ⟨u,_,rfl⟩ := (emitted A _).mp m
    obtain ⟨t,_,h⟩ := (dart_list A _ _).mp g
    exact ⟨t,h⟩
  rintro ⟨t,rfl⟩
  obtain ⟨u,⟨m,h⟩,_⟩ := leader A t
  exact ⟨_,(emitted A _).mpr ⟨u,m,rfl⟩,List.mem_map_of_mem h⟩

theorem once : (ringList A x).Nodup :=
  (no_repeat A x).map (fun _ _ e => Subtype.ext (congrArg Prod.fst e))

theorem ring_len : (ringList A x).length = (walk A x).length := List.length_map _

theorem order (i : ℕ) (h : i < (ringList A x).length) :
    (ringList A x)[i] = dart A ((cycles A)^[i] x) := by
  simp only [ringList,List.getElem_map,walk,List.getElem_iterate]

theorem successor (i : ℕ) (h : i < (ringList A x).length) :
    (ringList A x)[i].2 =
    ((ringList A x)[(i+1) % (ringList A x).length]'(Nat.mod_lt _ (by omega))).1 := by
  rw [order,order,ring_len,length_walk,Function.iterate_mod_minimalPeriod_eq,
    Function.iterate_succ_apply']
  rfl

theorem cycle_count (h : IsConnected (frontier (region F))) : (emit A).length = 1 :=
  (rings A).trans (corners A h)

theorem cycle_boundary :
    frontier (region F) = ⋃ L ∈ emit A, ⋃ e ∈ L, side e.1 e.2 := by
  rw [read_grid A]
  apply Subset.antisymm
  · intro z hz
    obtain ⟨v,hv⟩ := mem_iUnion.mp hz
    obtain ⟨L,m,g⟩ := (trace_iff A (dart A v)).mpr ⟨v,rfl⟩
    exact mem_iUnion₂.mpr ⟨L,m,mem_iUnion₂.mpr ⟨_,g,hv⟩⟩
  intro z hz
  obtain ⟨L,m,q⟩ := mem_iUnion₂.mp hz
  obtain ⟨e,g,t⟩ := mem_iUnion₂.mp q
  obtain ⟨v,rfl⟩ := (trace_iff A e).mp ⟨L,m,g⟩
  exact mem_iUnion.mpr ⟨v,t⟩

end SmallCover.Draft.Mesh.Rim


