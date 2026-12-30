import SmallCover.Draft.ReplayPieces
import SmallCover.Draft.ReplaySquares

/-! The same record is valid at any index of its event face. Counting repeated records preserves the approximation ratio. The inverse transport bounds every competing solution. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Reuse
set_option maxHeartbeats 2200000

open Ray Logic Grid Exchange Set DistrictData Planar
variable {n N M q H B : ℕ} {E : Fin n → Edge} {s : Offset} {P : Set Plane} {t u : RawTranslation}

abbrev Choices (a : Origin) (P : Set Plane) (M q : ℕ) := Jobs a P (M*q) q

theorem pieces_reuse (h : Boundary E P) (pr : proper E) (a : t ∈ origins H)
    (b : u ∈ origins H) (hp : 0 < H) (hq : 0 < q)
    (e : (moving E s (M*q) M q H).index t = (moving E s (M*q) M q H).index u) :
    let T := moving E s (M*q) M q H
    let I := Choices (shiftAt s M t) P M q
    let J := Choices (shiftAt s M u) P M q
    ∃ (r : I → Fin ((M*q+q)^2)) (i : I → T.Tag (rawTranslationPoint t)) (f : I → J),
      (∀ j : I, T.record (jobRule E P (r j)) (i j) = j.val ∧
        T.replay e (jobRule E P (r j)) (i j) = (f j).val) ∧
      ∀ A : Finset I, physicalCover (tileXY (shiftAt s M t) q P) M q A ↔
        physicalCover (tileXY (shiftAt s M u) q P) M q (A.image f) := by
  intro T I J
  choose r i g using fun j : I => tag_job h pr a hp hq j
  let f (j : I) : J := ⟨T.replay e (jobRule E P (r j)) (i j),
    replay_job h pr b hp hq e (r j) (i j) (g j).1 (g j).2.1⟩
  refine ⟨r,i,f,fun j => ⟨(g j).2.2,rfl⟩,fun A => ?_⟩
  have z := T.reuse_connected e (demandRule E P) (fun j => jobRule E P (r j)) i A
  have src (j : I) : T.record (jobRule E P (r j)) (i j) = j.val := (g j).2.2
  have dst (j : I) : T.replay e (jobRule E P (r j)) (i j) = (f j).val := rfl
  simp only [src,dst] at z
  have v := demand_exact (N:=M*q) (M:=M) (s:=s) h pr a hp hq
  have w := demand_exact (N:=M*q) (M:=M) (s:=s) h pr b hp hq
  change T.cut _ _ = _ at v w
  rw [v,w] at z
  simpa only [physicalCover,Set.subset_def,Set.mem_iUnion₂,Finset.mem_image,exists_prop,exists_exists_and_eq_and,Covers] using z

theorem ratio_reuse (h : Boundary E P) (pr : proper E) (a : t ∈ origins H)
    (b : u ∈ origins H) (hp : 0 < H) (hq : 0 < q)
    (e : (moving E s (M*q) M q H).index t = (moving E s (M*q) M q H).index u)
    (A : Finset (Choices (shiftAt s M t) P M q)) {α : ℝ} (ha : 0 ≤ α)
    (ok : physicalCover (tileXY (shiftAt s M t) q P) M q A)
    (best : ∀ U, physicalCover (tileXY (shiftAt s M t) q P) M q U → (A.card:ℝ) ≤ α*U.card) :
    (∃ S, physicalCover (tileXY (shiftAt s M u) q P) M q S ∧ S.card ≤ A.card) ∧
    ∀ V, physicalCover (tileXY (shiftAt s M u) q P) M q V → (A.card:ℝ) ≤ α*V.card := by
  obtain ⟨_,_,f,_,z⟩ := pieces_reuse h pr a b hp hq e
  obtain ⟨_,_,g,_,w⟩ := pieces_reuse h pr b a hp hq e.symm
  refine ⟨⟨_,(z A).mp ok,Finset.card_image_le⟩,fun V hv => ?_⟩
  exact (best _ ((w V).mp hv)).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr Finset.card_image_le) ha)

theorem sweep_reuse (h : Boundary E P) (pr : proper E) (a : t ∈ origins H)
    (b : u ∈ origins H) (hp : 0 < H) (hq : 0 < q)
    (e : (moving E s N M q H).index t = (moving E s N M q H).index u)
    (cross : PolygonParity E P) (he : EdgeHeight E B) (ha : originBits (shiftAt s M t) B) :
    let A := (tileProgram E (shiftAt s M t) B N q).val
    serves (localSet (shiftAt s M u) q P) A ∧
      ∀ V : Selection N q, serves (localSet (shiftAt s M u) q P) V → A.card ≤ V.card := by
  obtain ⟨ok,e'⟩ := tile_optimal h cross he ha hq N
  exact ⟨(squares_reuse h pr a b hp hq _ e).mp ok,fun V hv =>
    e' V ((squares_reuse h pr a b hp hq V e).mpr hv)⟩

end SmallCover.Draft.Reuse
