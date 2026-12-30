import SmallCover.Draft.EmbeddedSweep
import SmallCover.Draft.GlobalPurchase

/-! Theorem 31 for disconnected jobs. The returned shift, records and enumeration are fixed by the input and the bounded lattice counter. Correctness holds for all real competitors, including competitors with repeated squares. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Scheme
set_option maxHeartbeats 2200000

open Set Grid Ray Logic Exchange Planar Reuse Lattice
open Reuse.Template
variable {n B M q : ℕ} {E : Fin n → Edge} {P : Set Plane} {η δ : ℝ}

theorem fits_iff (Y : Set Plane) {N q : ℕ} (R : Selection N q) :
    fits (polyXY Y) N q R ↔ serves Y R := by
  unfold fits serves
  rw [xy.surjective.forall]
  have eq (p : Plane) (c : Placement N q) :
      xy p ∈ square N q c ↔ Sq ((q:ℝ)+1) (corner (N:=N) (q:=q) c) p := by
    simp [xy,square,box,window,Fin.forall_fin_two,corner,coord,Sq,and_assoc]
  simp only [show pane N = district N from rfl,tile_at,eq]

def sweepRecords (F : Counter) (E : Fin n → Edge) (B q : ℕ) (s : Shift M) :
    Records n M q (Placement (M*q) q) :=
  fun k => (representativePlan F E (offset s) B M q k).val
def sweepBill (F : Counter) (E : Fin n → Edge) (B q : ℕ) (s : Shift M) (k : Word n M q) :=
  bitCharge (sweepWidth n (placeWidth B M) (M*q) q) (representativePlan F E (offset s) B M q k).work

theorem disco_scheme (F : Counter) (h : Boundary E P) (pr : proper E) (co : IsCompact P)
    (inc : EdgeIncidence E) (he : EdgeHeight E B)
    (p : 0 < η) (le : η ≤ 1) (m : 0 < M) (a : 8 ≤ η*M) (z : 0 < q) (b : 1 ≤ δ*q) :
    let K := (M*q+q)^2
    let R := fun s : Shift M => sweepRecords F E B q s
    let s := purchase m (score F E B q R)
    costAll F E B q K (M:=M) (sweepBill F E B q) ≤
      wholeTime F n B M q K (tileTime n (placeWidth B M) (M*q) q) ∧
    (∀ w, score F E B q R w < 2^(blockSize (linesSize n M q) (B+M+2) K)) ∧
    report F E B q K s (R s) (disco (polyXY P) (1+δ)) (polyXY P)
      (readBox (polyXY P) z s) (fun _ => boxes (polyXY P)) η := by
  intro K R s
  have answer (w : Shift M) :=
    shift_sweep F h pr (polygon_parity h co inc) he (shift_ok w) z (startKey n M q)
  have localOpt (w : Shift M) (t) (ht : t ∈ frameTiles (frame B M)) :
      let S := loadRow E B q w (R w) t
      let X := scene (polyXY P) z w t
      fits X (M*q) q S ∧ ∀ V, fits X (M*q) q V → S.card ≤ V.card := by
    intro S X
    obtain ⟨_,g,c⟩ := (answer w).2.2 _ ((frame_mem (frame_positive B M)).mp ht)
    unfold X
    rw [scene_eq P z (frame B M)]
    exact ⟨(fits_iff _ _).mpr g,fun V v => c V ((fits_iff _ _).mp v)⟩
  refine buy F he m p le a _ _ _ R (readBox (polyXY P) z) (sweepBill F E B q)
    (fun w => (answer w).1) ?_ ?_ ?_
  · intro w k _
    exact (Finset.card_le_univ (R w k)).trans (by simp [Placement,K,sq])
  · intro w
    exact assemble_boxes z b (regular_xy h) (full_frame h co he z w)
      (fun t => Classical.choice (scene_cells h pr co he z w t)) _ (localOpt w)
  intro k u old w t ht
  obtain ⟨V,v,c⟩ := boxes_pay z old w t
  have g := ((localOpt w t ht).2 V v).trans c
  exact (Nat.cast_le.mpr g).trans (le_mul_of_one_le_left (by positivity) (by linarith))

end SmallCover.Draft.Scheme
