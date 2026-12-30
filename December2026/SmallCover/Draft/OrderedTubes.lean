import SmallCover.Draft.ListingTags
import SmallCover.Draft.PrintedTubes
import SmallCover.Draft.StrictJoint

/-! Generate tube descriptions using just finite lists, rational arithmetic and equality of input names. No enumeration by an abstract equivalence is evaluated. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000

open Set Grid
variable {E V : Type} {A : Finset Class}
def wireList (edges : List E) (colors : List ↥A) : List (Wire E A) :=
  edges.map Sum.inl ++
    (edges.product (colors.product ((List.finRange 3).product (List.finRange 4)))).map Sum.inr
theorem wireList_length (edges : List E) (colors : List ↥A) :
    (wireList edges colors).length = edges.length+edges.length*colors.length*12 := by
  simp only [wireList,List.length_append,List.length_map]
  change edges.length+(edges ×ˢ (colors ×ˢ (List.finRange 3 ×ˢ List.finRange 4))).length = _
  simp only [List.length_product,List.length_finRange]
  ring
theorem wireList_mem {edges : List E} {colors : List ↥A}
    (h : ∀ e, e ∈ edges) (g : ∀ c, c ∈ colors) (w : Wire E A) :
    w ∈ wireList edges colors := by
  rcases w with e | ⟨e,c,i,j⟩ <;> simp [wireList,List.mem_product,h,g]

variable [DecidableEq E] [DecidableEq V] (H : E → Class → V)
def emit (W : List (Wire E A)) (e : ℚ) (w : Wire E A) (k : CornerId) : TripleZ :=
  let L := roster H W
  let u := selectedEnd H w k.1
  writeCorner e L.length (serial L u) u k.2
def decodeHull (W : List (Wire E A)) (e : ℚ) (w : Wire E A) :=
  convexHull ℝ (range fun k => liftPoint (outputDen e (roster H W).length) (emit H W e w k))
def bodyUnion (W : List (Wire E A)) (e : ℚ) := ⋃ w, decodeHull H W e w

variable [Fintype E] {W : List (Wire E A)} {e : ℚ}
theorem emit_eq (h : ∀ w, w ∈ W) (e : ℚ) (w : Wire E A) (k : CornerId) :
    letI := listTags (roster H W)
    emit H W e w k = printHull H e w k := by
  dsimp only [emit,printHull]
  rw [roster_length H h,list_number (roster_eq H h) (List.nodup_dedup _)]

theorem decode_eq (h : ∀ w, w ∈ W) (r : RangeOK A (e:ℝ)) (w : Wire E A) :
    letI := listTags (roster H W)
    decodeHull H W e w = (realizationOf H r).body w := by
  letI := listTags (roster H W)
  change decodeHull H W e w = (realizationOf H r).body w
  rw [decodeHull,printed_hull H r,roster_length H h]
  exact congrArg (fun f : CornerId → TripleZ =>
    convexHull ℝ (range fun k => liftPoint (outputDen e (activeNodes H A).card) (f k)))
      (funext (emit_eq H h e w))

theorem emitted_solid (h : ∀ w, w ∈ W) (r : RangeOK A (e:ℝ)) :
    letI := listTags (roster H W)
    bodyUnion H W e = (realizationOf H r).solid := by
  letI := listTags (roster H W)
  exact congrArg Set.iUnion (funext (decode_eq H h r))

theorem emitted_bound (h : ∀ w, w ∈ W) (r : RangeOK A (e:ℝ)) (w : Wire E A)
    (k : CornerId) (i : Fin 3) :
    |emit H W e w k i| ≤ 2*outputDen e (roster H W).length+1 := by
  letI := listTags (roster H W)
  rw [roster_length H h,emit_eq H h e w k]
  have a := active_ends H A w
  have b : selectedEnd H w k.1 ∈ activeNodes H A := by
    unfold selectedEnd; split
    · exact a.1
    exact a.2
  exact printed_limit H r b k.2 i

end SmallCover.Draft.Stars
