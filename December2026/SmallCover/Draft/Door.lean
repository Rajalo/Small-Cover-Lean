import SmallCover.Draft.BarRim

/-! A bridge meeting just one vertical side of a rectangle removes an
open interval from its boundary. The two banks remain attached. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Bars
open Set Filter Topology
set_option maxHeartbeats 1800000


variable {l r b t w z u v c d : ℝ} {A B H : Set Plane}

structure Door (A H : Set Plane) (w c d : ℝ) : Prop where
  remainder : IsConnected (frontier A \ interior H)
  lower : (w,c) ∈ frontier A \ interior H
  upper : (w,d) ∈ frontier A \ interior H
  touches : (frontier A ∩ H).Nonempty
  overlap : (interior A ∩ interior H).Nonempty

theorem cut_side (sl : l < r) (shape : (w = l ∧ z = r) ∨ (w = r ∧ z = l))
    (enter : u < w) (leave : w < v) (far : z < u ∨ v < z)
    (low : b < c) (up : d < t) (mid : c < d) :
    Door (plate l r b t) (plate u v c d) w c d := by
  have w₀ : w ∈ Icc l r := by
    rcases shape with h|h <;> exact ⟨by linarith,by linarith⟩
  have z₀ : z ∈ Icc l r := by
    rcases shape with h|h <;> exact ⟨by linarith,by linarith⟩
  have face : w = l ∨ w = r := shape.imp And.left And.left
  have rear : z = l ∨ z = r := shape.elim (fun a => .inr a.2) (fun a => .inl a.2)
  have byW (p : Plane) (x : p.1 = w) (h : b ≤ p.2 ∧ p.2 ≤ t) :
      p ∈ frontier (plate l r b t) :=
    on_rim.mpr ⟨x.symm ▸ (show l ≤ w ∧ w ≤ r from w₀),h,
      face.elim (fun e => .inl (x.trans e)) (fun e => .inr (.inl (x.trans e)))⟩
  have eq : frontier (plate l r b t) \ interior (plate u v c d) = arc l r b t w z c d := by
    ext p
    rw [mem_diff,plate_open]
    constructor
    · rintro ⟨h,g⟩
      obtain ⟨a,e,k⟩ := on_rim.mp h
      by_cases bot : p.2 = b
      · exact .inl (.inl (.inl (.inr ⟨a,bot⟩)))
      by_cases top : p.2 = t
      · exact .inl (.inl (.inr ⟨a,top⟩))
      have side : p.1 = w ∨ p.1 = z := by
        rcases k with k|k|k|k
        · exact shape.elim (fun q => .inl (k.trans q.1.symm)) (fun q => .inr (k.trans q.2.symm))
        · exact shape.elim (fun q => .inr (k.trans q.2.symm)) (fun q => .inl (k.trans q.1.symm))
        · contradiction
        · contradiction
      rcases side with x|x
      · by_cases j : p.2 ≤ c
        · exact .inl (.inr ⟨x,e.1,j⟩)
        · have h' : d ≤ p.2 := le_of_not_gt fun y => g
            ⟨by rw [x];exact ⟨enter,leave⟩,lt_of_not_ge j,y⟩
          exact .inr ⟨x,h',e.2⟩
      exact .inl (.inl (.inl (.inl ⟨x,e⟩)))
    simp only [arc,horiz,vert,mem_union,mem_prod,mem_Icc,mem_singleton_iff]
    rintro ((((⟨e,y⟩|⟨x,e⟩)|⟨x,e⟩)|⟨e,y⟩)|⟨e,y⟩)
    · refine ⟨on_rim.mpr ⟨by rw [e]; exact z₀,y,?_⟩,?_⟩
      · exact rear.elim (fun h => .inl (e.trans h)) (fun h => .inr (.inl (e.trans h)))
      · intro h; rcases far with h'|h' <;> linarith
    · exact ⟨on_rim.mpr ⟨x,by rw [e];exact ⟨le_rfl,by linarith⟩,.inr (.inr (.inl e))⟩,
        fun h => by linarith⟩
    · exact ⟨on_rim.mpr ⟨x,by rw [e];exact ⟨by linarith,le_rfl⟩,.inr (.inr (.inr e))⟩,
        fun h => by linarith⟩
    · exact ⟨byW p e ⟨y.1,by linarith⟩,fun h => by linarith⟩
    · exact ⟨byW p e ⟨by linarith,y.2⟩,fun h => by linarith⟩
  refine ⟨eq.symm ▸ arc_conn low.le up.le (by linarith) w₀ z₀,?_,?_,?_,?_⟩
  · rw [eq]; exact .inl (.inr ⟨rfl,low.le,le_rfl⟩)
  · rw [eq]; exact .inr ⟨rfl,le_rfl,up.le⟩
  · exact ⟨(w,c),byW _ rfl ⟨low.le,(mid.trans up).le⟩,⟨enter.le,leave.le⟩,le_rfl,mid.le⟩
  · have g : max l u < min r v :=
      max_lt (lt_min sl (w₀.1.trans_lt leave)) (lt_min (enter.trans_le w₀.2) (enter.trans leave))
    obtain ⟨x,f⟩ := nonempty_Ioo.mpr g
    obtain ⟨y,h⟩ := nonempty_Ioo.mpr mid
    obtain ⟨⟨i,j⟩,a,e⟩ : (l < x ∧ u < x) ∧ x < r ∧ x < v :=
      ⟨max_lt_iff.mp f.1,lt_min_iff.mp f.2⟩
    exact ⟨(x,y),plate_open.mpr ⟨⟨i,a⟩,low.trans h.1,h.2.trans up⟩,
      plate_open.mpr ⟨⟨j,e⟩,h⟩⟩

end SmallCover.Draft.Mesh.Bars
