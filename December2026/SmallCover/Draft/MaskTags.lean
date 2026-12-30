import SmallCover.Draft.ReplayRatio

/-! Translate the local database masks to geometric labels. A standard overlay can retain a sample of each of its cells. Any sample of any matching start gives the same closed component. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Reuse
set_option maxHeartbeats 2200000

open Ray Logic Grid Exchange Set DistrictData
variable {n N q M H d : ℕ} {E : Fin n → Edge} {s : Offset} {P : Set Plane} {t : RawTranslation}
  {O : Overlay d} {Q : Set XY}
theorem mask_start (D : Diagram O Q (cuts N q)) (p : Fin d → XY)
    (sample : ∀ i, p i ∈ D.D.region i) (A : Job Q N q) (j : Site d ((N+q)^2))
    (a : j ∈ (read O N q).starts) (e : (read O N q).bits j = code (fromDiagram D) A) :
    (district N ∩ win q (anchor N q j.1)).Nonempty ∧
    p j.2 ∈ interior Q ∩ win q (anchor N q j.1) ∧
    Grid.region Q q (anchor N q j.1) (p j.2) = A.val := by
  let G := fromDiagram D
  have b := Finset.mem_filter.mp a
  have y := (alive_iff G j.1 j.2 _ (sample _)).mp b.2.2
  have g := (usable_iff G j.1).mp b.2.1
  refine ⟨g,y,?_⟩
  have m := (D.poly j.2).isPreconnected.subset_connectedComponentIn (sample _)
    (active_cells G j.1 j.2 ⟨_,sample _,y⟩) (D.D.base_mem _)
  have h : Grid.region Q q (G.z j.1) (p j.2) = Grid.region Q q (G.z j.1) (D.D.base j.2) :=
    congrArg closure (connectedComponentIn_eq m)
  apply h.trans
  ext x
  obtain ⟨i,u⟩ := D.D.cover x
  exact (bits_iff G a i x u).symm.trans ((congrArg (fun f : Mask d => f i = true) e).to_iff.trans (code_iff G A i x u))

theorem mask_to_tag (h : Boundary E P) (pr : proper E) (ht : t ∈ origins H)
    (hp : 0 < H) (hq : 0 < q)
    (D : Diagram O (tileXY (shiftAt s M t) q P) (cuts N q)) (p : Fin d → XY)
    (sample : ∀ i, p i ∈ D.D.region i)
    (A : Jobs (shiftAt s M t) P N q) (j : Site d ((N+q)^2))
    (a : j ∈ (read O N q).starts) (e : (read O N q).bits j = code (fromDiagram D) A) :
    let T := moving E s N M q H
    ∃ i : T.Tag (rawTranslationPoint t), i.val = readSigns T (rawTranslationPoint t) (p j.2) ∧
      (district N ∩ win q (anchor N q j.1)).Nonempty ∧
      jobRule E P j.1 i.val ∧ T.record (jobRule E P j.1) i = A.val := by
  intro T
  obtain ⟨meet,y,z⟩ := mask_start D p sample A j a e
  obtain ⟨i,hi⟩ := realizedRegion_cover T.planes (T.offset (rawTranslationPoint t)) (p j.2)
  have eq := job_exact (M:=M) (s:=s) h pr ht hp hq j.1
  change T.cut _ _ = _ at eq
  have g := record_at T (jobRule E P j.1) i hi (by rw [eq]; exact y)
  refine ⟨i,funext fun k => ((AffineSign.holds_iff _ _).mp (hi k)).symm,meet,g.1,?_⟩
  rw [g.2,eq]
  exact z

end SmallCover.Draft.Reuse
