import SmallCover.Draft.RimLists
import SmallCover.Draft.ChannelTest

/-! Three demonstrations. The first uses the connected graph construction.
The second runs both simple polygon transformations on a small frame.
The last emits an outer cycle and a hole on a four-by-four grid.
The proofs of the claims made about them are independent of evaluation. -/
open SmallCover.Draft.Mesh SmallCover.Draft.Mesh.Bars SmallCover.Draft.Mesh.Surgery

#eval let d := reduceGraph (m := 4) [(0, 1)] 2
      (d.budget, d.denominator, d.faces.length, d.faces.take 1)
#eval let d := simplify ringDemo
      (d.budget, d.denominator, d.faces.length)
#eval hitHeight ringDemo.faces 2 4
#eval openHoles ringDemo Demo.startX Demo.startY


namespace SmallCover.Draft.Mesh.Rim
open Bars

def frame : List Rect := [((0,0),(4,1)),((0,3),(4,4)),((0,0),(1,4)),((3,0),(4,4))]

theorem frame_ok : Grid frame 4 := by
  constructor <;> simp [frame,positive,noOpposite,entries,withinBox,squareHull]

#eval (emit frame_ok).map List.length
#guard (emit frame_ok).map List.length == [16,8]

end SmallCover.Draft.Mesh.Rim
