import SmallCover.Draft.ChannelScan

/-! Executable opening at the marked top edges. Input coordinates
are integer numerators. Only marked columns are scanned individually.
The result uses a common denominator multiplied by 16(n+1). -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Surgery
open Set Filter Topology
set_option maxHeartbeats 2800000

open Bars

open Cycles
variable {n : ℕ} {L : List Rect} {a b : Fin n → ℤ} {D : Cycles n} {d : ℤ}

def enlarge (d : ℤ) (e : Rect) : Rect :=
  ((d*e.1.1,d*e.1.2),(d*e.2.1,d*e.2.2))

def eachSide (i : Fin n) (x y z : ℤ) : List Rect :=
  let d := factor n
  let u := d*x+4*((i.val:ℤ)+1)
  [((d*x,d*y),(u-1,d*z)),((u+1,d*y),(d*(x+1),d*z))]

def mouths (L : List Rect) (a b : Fin n → ℤ) :=
  (List.finRange n).flatMap (fun i => eachSide i (a i) (b i) (hitHeight L (a i) (b i)))

def cutFaces (L : List Rect) (a b : Fin n → ℤ) :=
  (fixedFaces L a b).map (enlarge (factor n)) ++ mouths L a b

def openHoles (q : Drawing) (a b : Fin n → ℤ) : Drawing :=
  ⟨q.budget,factor n*q.denominator,cutFaces q.faces a b⟩

theorem enlarged_box (hd : 0 < d) (e : Rect) (p : Plane) :
    ((d:ℝ)*p.1,(d:ℝ)*p.2) ∈ box (enlarge d e) ↔ p ∈ box e := by
  have h : (0:ℝ) < d := by positivity
  simp only [box,enlarge,mem_prod,mem_Icc,Int.cast_mul,mul_le_mul_iff_of_pos_left h]

theorem scaled_list (hd : 0 < d) (L : List Rect) :
    unitImage d (material (entries (L.map (enlarge d)))) = material (entries L) := by
  ext p
  rw [to_mesh hd]
  constructor
  · intro h
    obtain ⟨_,w,v⟩ := mem_iUnion₂.mp h
    obtain ⟨e,u,rfl⟩ := List.mem_map.mp w
    exact mem_iUnion₂.mpr ⟨e,u,(enlarged_box hd e p).mp v⟩
  intro h
  obtain ⟨e,u,v⟩ := mem_iUnion₂.mp h
  exact mem_iUnion₂.mpr ⟨_,List.mem_map.mpr ⟨e,u,rfl⟩,(enlarged_box hd e p).mpr v⟩

theorem side_boxes (D : Cycles n) (i : Fin n) (p : Plane) :
    ((factor n:ℝ)*p.1,(factor n:ℝ)*p.2) ∈ material
      (entries (eachSide i (D.a i) (D.bar i).bot (D.bar i).top)) ↔ p ∈ D.halves i := by
  have z : (0:ℝ) < factor n := by exact_mod_cast factor_pos n
  have left : (factor n:ℝ)*D.l i =
      ((factor n * D.a i + 4*((i.val:ℤ)+1)-1 : ℤ):ℝ) := by
    unfold Cycles.l lo factor
    push_cast
    rw [mul_add,mul_div_cancel₀ _ (by positivity)]
    ring
  have right : (factor n:ℝ)*D.r i =
      ((factor n * D.a i + 4*((i.val:ℤ)+1)+1 : ℤ):ℝ) := by
    unfold Cycles.r hi factor
    push_cast
    rw [mul_add,mul_div_cancel₀ _ (by positivity)]
    ring
  unfold eachSide
  dsimp only
  rw [head_entries,head_entries,entries_empty,insert_empty_eq,insert_eq,material_union,one_face,one_face]
  simp only [halves,mem_union,box,plate_mem,mem_prod,mem_Icc,← left,← right]
  simp only [Int.cast_mul,Int.cast_add,Int.cast_one,mul_le_mul_iff_of_pos_left z]
  rfl

theorem Ready.emission (h : Ready L a b D) :
    unitImage (factor n) (material (entries (mouths L a b))) = ⋃ i, D.halves i := by
  have g (i : Fin n) : eachSide i (a i) (b i) (hitHeight L (a i) (b i)) =
      eachSide i (D.a i) (D.bar i).bot (D.bar i).top := by
    rw [h.scanned,h.base,h.col]
  ext p
  rw [to_mesh (factor_pos n)]
  constructor
  · intro s
    obtain ⟨e,m,u⟩ := mem_iUnion₂.mp s
    obtain ⟨i,_,v⟩ := List.mem_flatMap.mp m
    rw [g] at v
    exact mem_iUnion.mpr ⟨i,(side_boxes D i p).mp (mem_iUnion₂.mpr ⟨e,v,u⟩)⟩
  intro s
  obtain ⟨i,u⟩ := mem_iUnion.mp s
  obtain ⟨e,m,v⟩ := mem_iUnion₂.mp ((side_boxes D i p).mpr u)
  exact mem_iUnion₂.mpr ⟨e,List.mem_flatMap.mpr ⟨i,List.mem_finRange _,by rw [g]; exact m⟩,v⟩

theorem Ready.drawn (h : Ready L a b D) :
    unitImage (factor n) (material (entries (cutFaces L a b))) = D.Q := by
  have eq : entries (cutFaces L a b) = entries ((fixedFaces L a b).map (enlarge (factor n))) ∪
      entries (mouths L a b) := by ext; simp [cutFaces,entries]
  have dist (U V : Set Plane) :
      unitImage (factor n) (U ∪ V) = unitImage (factor n) U ∪ unitImage (factor n) V := image_union _ _ _
  rw [eq,material_union,dist,scaled_list (factor_pos n),h.unmarked,h.emission,D.pieces]

end SmallCover.Draft.Mesh.Surgery


