import SmallCover.Draft.TileRules

/-! A connected local candidate can be named by a square and one sign vector. Replay preserves the demand cover including all boundary points. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Reuse
set_option maxHeartbeats 2200000

open Ray Logic Grid Exchange Set DistrictData CellSystem
variable {n N M q H : ℕ} {E : Fin n → Edge} {s : Offset} {P : Set Plane} {t u : RawTranslation}

theorem record_at {J : Type} [Fintype J] [DecidableEq J] (T : Template J)
    {p : Param} (D : Template.Label J → Prop)
    (i : T.Tag p) {x : XY} (hx : x ∈ affineCell T.planes (T.offset p) i.val)
    (valid : x ∈ T.cut p D) :
    D i.val ∧ T.record D i = closure (connectedComponentIn (T.cut p D) x) := by
  have g {y : XY} (hy : y ∈ affineCell T.planes (T.offset p) i.val) :
      y ∈ T.cut p D ↔ D i.val := by
    have h : (fun j => affineSign (affineValue (T.planes j) (T.offset p j) y)) = i.val :=
      funext fun j => (AffineSign.holds_iff _ _).mp (hy j)
    change D (fun j => affineSign (affineValue (T.planes j) (T.offset p j) y)) ↔ _
    rw [h]
  let A := affineCellSystem T.planes (T.offset p)
  have sub : A.region i ⊆ T.cut p D := fun _ hy => (g hy).mpr ((g hx).mp valid)
  have e := (A.preconnected i).subset_connectedComponentIn (A.base_mem i) sub hx
  exact ⟨(g hx).mp valid,congrArg closure (connectedComponentIn_eq e)⟩

abbrev Jobs (a : Origin) (P : Set Plane) (N q : ℕ) :=
  Local (tileXY a q P) (district N) q
theorem tag_job (h : Boundary E P) (pr : proper E) (a : t ∈ origins H)
    (hp : 0 < H) (hq : 0 < q) (A : Jobs (shiftAt s M t) P N q) :
    let T := moving E s N M q H
    ∃ (r : Fin ((N+q)^2)) (i : T.Tag (rawTranslationPoint t)),
      (district N ∩ win q (anchor N q r)).Nonempty ∧
      jobRule E P r i.val ∧ T.record (jobRule E P r) i = A.val := by
  intro T
  obtain ⟨z,meet,y,hy,e⟩ := A.property
  obtain ⟨r,rfl⟩ := anchor_all z meet
  obtain ⟨i,hi⟩ := realizedRegion_cover T.planes (T.offset (rawTranslationPoint t)) y
  have u := job_exact (M:=M) (s:=s) h pr a hp hq r
  have g := record_at T (jobRule E P r) i hi (by unfold T; rw [u]; exact hy)
  refine ⟨r,i,meet,g.1,?_⟩
  rw [g.2,e,Grid.region]
  exact congrArg closure (congrArg (fun D => connectedComponentIn D y) u)

theorem replay_job (h : Boundary E P) (pr : proper E) (b : u ∈ origins H)
    (hp : 0 < H) (hq : 0 < q)
    (e : (moving E s N M q H).index t = (moving E s N M q H).index u)
    (r : Fin ((N+q)^2)) (i : (moving E s N M q H).Tag (rawTranslationPoint t))
    (meet : (district N ∩ win q (anchor N q r)).Nonempty) (valid : jobRule E P r i.val) :
    (moving E s N M q H).replay e (jobRule E P r) i ∈
      pieces (tileXY (shiftAt s M u) q P) q (district N) := by
  let T := moving E s N M q H
  obtain ⟨x,hx⟩ := (T.same_labels e i.val).mp (realizedRegion_nonempty _ _ i)
  obtain ⟨mem,g⟩ := T.replay_at e (jobRule E P r) i hx valid
  have eq := job_exact (s:=s) (M:=M) h pr b hp hq r
  change T.cut (rawTranslationPoint u) _ = _ at eq
  rw [eq] at mem g
  exact ⟨_,meet,x,mem,g⟩

end SmallCover.Draft.Reuse
