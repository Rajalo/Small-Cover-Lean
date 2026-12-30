import SmallCover.Draft.RawCut

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip.Position.Raw
set_option maxHeartbeats 2000000

open Set Grid Events
open Filter Topology Stars
variable {M : Set Space} {L : List Facet} {f g : Facet}

variable {L' : Set Space} {x v : Space} {p : Blade} {r : ℝ}

theorem translate_limit (op : IsOpen M) (fin : L'.Finite) (nz : ∀ n ∈ L', n ≠ 0)
    (wall : ∀ y ∈ Metric.ball x r, y ∈ frontier M → ∃ n ∈ L', eval n y = eval n x)
    (perp : ∀ n ∈ L', functional n v = 0) {y}
    (hy : y ∈ Metric.ball x r) (ht : y+v ∈ Metric.ball x r) (a : y ∈ closure M) :
    y+v ∈ closure M := by
  apply mem_closure_iff.mpr
  intro W ow yw
  let U := Metric.ball x r
  let B := U ∩ (fun z => z+v) ⁻¹' (U ∩ W)
  have bo : IsOpen B := Metric.isOpen_ball.inter ((Metric.isOpen_ball.inter ow).preimage
    (continuous_id.add continuous_const))
  obtain ⟨z,⟨⟨zu,⟨zt,zs⟩⟩,zm⟩,g⟩ := dense_clear L' fin nz x (bo.inter op)
    (mem_closure_iff.mp a B bo ⟨hy,ht,yw⟩)
  have avoid : ∀ w ∈ segment ℝ z (z+v), w ∉ frontier M := by
    intro w mw fw
    obtain ⟨n,hn,eq⟩ := wall w ((convex_ball x r).segment_subset zu zt mw) fw
    apply g n hn
    obtain ⟨s,q,_,_,eq',rfl⟩ := mw
    simp only [← value,map_add,map_smul,perp n hn,add_zero,← add_smul,eq',one_smul] at eq
    exact eq
  have join := Ray.same_side (convex_segment (𝕜:=ℝ) z (z+v)).isPreconnected avoid
    (left_mem_segment _ _ _) (right_mem_segment _ _ _)
  rw [op.interior_eq] at join
  exact ⟨_,zs,join.mp zm⟩

theorem translate_open (op : IsOpen M) (reg : interior (closure M) = M)
    (fin : L'.Finite) (nz : ∀ n ∈ L', n ≠ 0)
    (wall : ∀ y ∈ Metric.ball x r, y ∈ frontier M → ∃ n ∈ L', eval n y = eval n x)
    (perp : ∀ n ∈ L', functional n v = 0) {y}
    (hy : y ∈ Metric.ball x r) (ht : y+v ∈ Metric.ball x r) (a : y ∈ M) :
    y+v ∈ M := by
  let U := Metric.ball x r
  let B := (fun z => z-v) ⁻¹' (M ∩ U) ∩ U
  have bo : IsOpen B := ((op.inter Metric.isOpen_ball).preimage
    (continuous_id.sub continuous_const)).inter Metric.isOpen_ball
  apply reg.subset
  refine interior_maximal ?_ bo ⟨?_,ht⟩
  · rintro z ⟨⟨mz,b⟩,k⟩
    simpa using translate_limit op fin nz wall perp b
      (by simpa using k : (z-v)+v ∈ Metric.ball x r) (subset_closure mz)
  change (y+v)-v ∈ M ∩ U
  rw [add_sub_cancel_right]
  exact ⟨a,hy⟩

def productAt (M : Set Space) (p : Blade) (x : Space) :=
  ∃ (r : ℝ) (v : Space), 0 < r ∧ v p.1 = 1 ∧
    ∀ y ∈ Metric.ball x r, ∀ t : ℝ, y+t • v ∈ Metric.ball x r →
      ((y ∈ M ↔ y+t • v ∈ M) ∧ (y ∈ closure M ↔ y+t • v ∈ closure M))

theorem product (S : Sheet M L) (a : transverse M p) (h : x ∈ plane p) :
    productAt M p x := by
  obtain ⟨A,⟨fin,nz,car⟩,bad⟩ := a _ h
  obtain ⟨r,hr,c⟩ := Metric.mem_nhds_iff.mp car
  obtain ⟨v,u,w⟩ := slides p.1 bad
  have wall : ∀ y ∈ Metric.ball x r, y ∈ frontier M → ∃ n ∈ A, eval n y = eval n x :=
    fun _ m => c m
  have perp (t : ℝ) (n) (l : n ∈ A) : functional n (t • v) = 0 := by
    rw [map_smul,w n l,smul_zero]
  refine ⟨r,v,hr,u,?_⟩
  intro y m t k
  have e : y + t • v + (-t) • v = y := by rw [neg_smul,add_neg_cancel_right]
  have j := e.symm ▸ m
  refine ⟨⟨translate_open S.op S.solid fin nz wall (perp t) m k,?_⟩,
    translate_limit S.op fin nz wall (perp t) m k,?_⟩
  · intro z
    exact e ▸ translate_open S.op S.solid fin nz wall (perp (-t)) k j z
  intro z
  exact e ▸ translate_limit S.op fin nz wall (perp (-t)) k j z

end SmallCover.Draft.Clip.Position.Raw
