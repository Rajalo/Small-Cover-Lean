import SmallCover.Draft.TubeBoxes
import SmallCover.Draft.FanScan

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars.Fans
set_option maxHeartbeats 2000000

open Set Grid Events

abbrev FaceIndex := FMRow Bound
abbrev TestId (I : Type) := Option (I × FaceIndex)
def faceIds := (Finset.univ : Finset FaceIndex).toList
variable {I : Type} (ids : List I) (r : I → BoxEnds)
def rowList : List (TestId I) := none :: (ids.product faceIds).map some
def allRows : TestId I → Row
  | none => blank
  | some (i,j) => projected (constraints (r i)) j
def unionMask (σ : TestId I → AffineSign) : Bool :=
  ids.any fun i => faceIds.all fun j => decide (σ (some (i,j)) ≠ .negative)

theorem rowList_length : (rowList ids).length = ids.length*72+1 := by
  have e : faceIds.length = 72 := by
    simp [faceIds,FaceIndex,FMRow,Bound]
  change ((ids ×ˢ faceIds).map some).length + 1 = _
  rw [List.length_map,List.length_product,e]

variable {ids r}
theorem rowList_mem (all : ∀ i, i ∈ ids) (j) : j ∈ rowList ids := by
  rcases j with _|⟨i,k⟩ <;> simp [rowList,faceIds,List.mem_product,all]
theorem rowList_size {n : ℕ} (q : ∀ i u v k, RatBits (r i u v k) n) (j) :
    (allRows r j).sized (8*n+5) := by
  rcases j with _|⟨i,k⟩
  · exact blank_size _
  exact (proj_size _ (constraint_size (q i)) k).grow (by omega)
theorem sign_ge (v : ℝ) : affineSign v ≠ .negative ↔ 0 ≤ v := by
  simp [← not_lt,show affineSign v = .negative ↔ v < 0 from (AffineSign.holds_iff _ _).symm]

theorem mask_exact (all : ∀ i, i ∈ ids) {a b : I → Space} {w : ℝ}
    (g : ∀ i, describes (r i) (a i) (b i) w) (hw : 0 ≤ w) :
    represents (allRows r) (unionMask ids)
      (⋃ i, Metric.cthickening w (segment ℝ (a i) (b i))) := by
  intro x
  simp only [unionMask,List.any_eq_true,List.all_eq_true,decide_eq_true_eq,all,true_and,faceIds,
    Finset.mem_toList,Finset.mem_univ,true_implies,mem_iUnion,key,value,sign_ge]
  exact exists_congr fun i => box_iff (g i) hw

def corner (F : Hulls I) (i : I) : BoxEnds := fun u v k =>
  (F.points i (u,fun _ => !v) k:ℚ) / F.den
theorem corner_bits {F : Hulls I} {n} (q : F.sized n) (i u v k) :
    RatBits (corner F i u v k) n :=
  ⟨_,F.den,rfl,by have := q.1; omega,q.2.2 _ _ _,q.2.1⟩

variable {E V : Type} [DecidableEq E] [DecidableEq V] [Fintype E] {A : Finset Class}
    (H : E → Class → V) {W : List (Wire E A)} {e : ℚ}
theorem printed_boxes (all : ∀ i, i ∈ W) (rge : RangeOK A (e:ℝ)) (i : Wire E A) :
    letI := listTags (roster H W)
    let p := position H A (e:ℝ)
    describes (corner (buildHulls H W e) i)
      (p (endpoints H i).1) (p (endpoints H i).2) (width H A (e:ℝ)) := by
  letI := listTags (roster H W)
  intro p u v k
  dsimp only [corner,buildHulls]
  push_cast
  rw [emit_eq H all,roster_length H all]
  change liftPoint _ (writeCorner _ _ _ _ _) k = _
  rw [printed_value H A rge.hp (selectedEnd H i u) _ k]
  cases u <;> cases v <;> rfl

theorem union_exact (all : ∀ i, i ∈ W) (rge : RangeOK A (e:ℝ)) :
    represents (allRows (corner (buildHulls H W e))) (unionMask W) (bodyUnion H W e) := by
  letI := listTags (roster H W)
  have g := mask_exact all (printed_boxes H all rge) (width_safe H rge).pos.le
  rw [emitted_solid H all rge]
  exact g

end SmallCover.Draft.Stars.Fans

