import SmallCover.Draft.PieceToken

/-! Select the first matching entry of a component mask. Labels are read at its sample. The resulting finite table, with all geometry removed, decodes to a cover throughout the event face. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Reuse
set_option maxHeartbeats 2200000

open Ray Logic Grid Exchange Set DistrictData Template
variable {n N M q H d : ℕ} {E : Fin n → Edge} {s : Offset} {P : Set Plane} {t u : RawTranslation}
  {O : Overlay d}

def writeMask (O : Overlay d) (N q : ℕ) (labels : Fin d → Label (Lines n N q))
    (b : Mask d) (m : b ∈ (read O N q).masks) : Token n N q :=
  let j := chooseSite O N q b m
  (j.1,labels j.2)

def tokenAt (E : Fin n → Edge) (s : Offset) (H : ℕ)
    (D : Diagram O (tileXY (shiftAt s M t) q P) (cuts N q))
    (p : Fin d → XY) (A : Jobs (shiftAt s M t) P N q) : Token n N q :=
  let b := code (fromDiagram D) A
  writeMask O N q (fun j => readSigns (moving E s N M q H) (rawTranslationPoint t) (p j))
    b ((code_image (fromDiagram D) b).mpr ⟨A,rfl⟩)

theorem token_valid (h : Boundary E P) (pr : proper E) (ht : t ∈ origins H)
    (hp : 0 < H) (hq : 0 < q)
    (D : Diagram O (tileXY (shiftAt s M t) q P) (cuts N q)) (p : Fin d → XY)
    (a : ∀ i, p i ∈ D.D.region i) (A : Jobs (shiftAt s M t) P N q) :
    let w := tokenAt E s H D p A
    let T := moving E s N M q H
    ∃ (r : Fin ((N+q)^2)) (i : T.Tag (rawTranslationPoint t)),
      w = (r,i.val) ∧ (district N ∩ win q (anchor N q r)).Nonempty ∧
      jobRule E P r i.val ∧ T.record (jobRule E P r) i = A.val := by
  intro w T
  let b := code (fromDiagram D) A
  have m := (code_image (fromDiagram D) b).mpr ⟨A,rfl⟩
  let j := chooseSite O N q b m
  have g := chosen_site b m
  obtain ⟨i,e,v⟩ := mask_to_tag h pr ht hp hq D p a A j g.1 g.2
  exact ⟨j.1,i,congrArg (Prod.mk j.1) e.symm,v⟩

def delivers (E : Fin n → Edge) (s : Offset) (P : Set Plane) (M q H : ℕ)
    (u : RawTranslation) (L : Finset (Token n (M*q) q)) :=
  let Q := tileXY (shiftAt s M u) q P
  let R := unpackToken E s P (M*q) M q H u
  (∀ w ∈ L, R w ∈ pieces Q q (district (M*q))) ∧
    closure (interior Q ∩ district (M*q)) ⊆ ⋃ w ∈ L, R w

theorem table_replay (h : Boundary E P) (pr : proper E) (ht : t ∈ origins H)
    (hp : 0 < H) (hq : 0 < q)
    (D : Diagram O (tileXY (shiftAt s M t) q P) (cuts (M*q) q)) (p : Fin d → XY)
    (a : ∀ i, p i ∈ D.D.region i) (A : Finset (Choices (shiftAt s M t) P M q))
    (cov : physicalCover (tileXY (shiftAt s M t) q P) M q A) :
    let L := A.image (tokenAt E s H D p)
    let T := moving E s (M*q) M q H
    L.card = A.card ∧ ∀ u ∈ origins H, T.index t = T.index u → delivers E s P M q H u L := by
  intro L T
  let I := Choices (shiftAt s M t) P M q
  choose r i w g v z using fun j : I => token_valid h pr ht hp hq D p a j
  have dec (j : I) :
      unpackToken E s P (M*q) M q H t (tokenAt E s H D p j) = j.val := by
    rw [w j,unpack_eq]; exact z j
  have inj : Function.Injective (tokenAt E s H D p) := by
    intro x y eq
    apply Subtype.ext
    rw [← dec x,eq,dec]
  refine ⟨Finset.card_image_of_injective _ inj,?_⟩
  intro u hu e
  have dest (j : I) :
      unpackToken E s P (M*q) M q H u (tokenAt E s H D p j) =
        T.replay e (jobRule E P (r j)) (i j) := by rw [w j]; exact unpack_replay e _ _ (v j)
  constructor
  · intro y hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    rw [dest]
    exact replay_job h pr hu hp hq e _ _ (g j) (v j)
  have tr := T.reuse_connected e (demandRule E P) (fun j => jobRule E P (r j)) i A
  have c := demand_exact (N:=M*q) (M:=M) (s:=s) h pr ht hp hq
  have b := demand_exact (N:=M*q) (M:=M) (s:=s) h pr hu hp hq
  change T.cut _ _ = _ at c b
  rw [c,b] at tr
  intro x hx
  obtain ⟨j,hj,m⟩ := tr.mp (by
    intro y hy
    obtain ⟨k,hk,l⟩ := mem_iUnion₂.mp (cov hy)
    exact ⟨k,hk,(z k).symm.subset l⟩) x hx
  exact mem_iUnion₂.mpr ⟨_,Finset.mem_image_of_mem _ hj,(dest j).symm.subset m⟩

end SmallCover.Draft.Reuse
