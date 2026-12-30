import SmallCover.Draft.FaceCharge
import SmallCover.Draft.ReplayRatio

/-! A single price per live sign vector and one sweep answer per such price. The bit budget includes enumeration, all counts, origin extraction, local optimization and the output table. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Reuse
set_option maxHeartbeats 2200000

open Ray Logic Grid Exchange Set Planar Lattice Template
variable {n B q M : ℕ} {E : Fin n → Edge} {s : Offset} {P : Set Plane}

abbrev shiftModel (E : Fin n → Edge) (s : Offset) (B M q : ℕ) :=
  moving E s (M*q) M q (frame B M)
def eventWidth (B M q : ℕ) := 16*formWidth B M (M*q) q+5
theorem model_bits (he : EdgeHeight E B) (hs : isShift s M) (q : ℕ) :
    (shiftModel E s B M q).bounded (eventWidth B M q) := by
  obtain ⟨a,b,c⟩ := forms_fit he hs (M*q) q
  have g : eventWidth B M q = rationalEventBits 2 (formWidth B M (M*q) q) := by
    simp [eventWidth,rationalEventBits]; ring
  rw [g]
  exact ⟨fun i k => signEvents_bits _ _ _ a (fun j => c j k) i,signEvents_bits _ _ _ a b⟩

abbrev Seed (n M q : ℕ) := Ev (Lines n (M*q) q)
abbrev Word (n M q : ℕ) := Key (Lines n (M*q) q)
def linesSize (n M q : ℕ) := n+2*(M*q+2*q+1)
def originFor (F : Counter) (E : Fin n → Edge) (s : Offset) (B M q : ℕ) (k : Word n M q) :=
  shiftAt s M ((shiftModel E s B M q).pick F (frame B M) k)
theorem shift_budget (F : Counter) (he : EdgeHeight E B) (hs : isShift s M)
    (r : Seed n M q) (K U : ℕ) (solve : Word n M q → ℕ)
    (b : ∀ k ∈ (shiftModel E s B M q).live F (frame B M) r, solve k ≤ U) :
    let T := shiftModel E s B M q
    (T.live F (frame B M) r).card ≤ keyCap (linesSize n M q) ∧
    T.charge F (frame B M) (B+M+2) (eventWidth B M q) K r solve ≤
      shiftTime F (linesSize n M q) (B+M+2) (eventWidth B M q) K U := by
  intro T
  rw [linesSize,← lines_count]
  exact ⟨T.live_bound F _ _,T.pricing_time F r le_rfl (model_bits he hs q) _ _ solve b⟩

def representativePlan (F : Counter) (E : Fin n → Edge) (s : Offset)
    (B M q : ℕ) (k : Word n M q) :=
  tileProgram E (originFor F E s B M q k) (placeWidth B M) (M*q) q

theorem shift_sweep (F : Counter) (h : Boundary E P) (pr : proper E) (cross : PolygonParity E P)
    (he : EdgeHeight E B) (hs : isShift s M) (hq : 0 < q) (r : Seed n M q) :
    let T := shiftModel E s B M q
    let H := frame B M
    let R := representativePlan F E s B M q
    let w := placeWidth B M
    let fees := fun k => (R k).val.card
    let work := fun k => bitCharge (sweepWidth n w (M*q) q) (R k).work
    T.charge F H (B+M+2) (eventWidth B M q) ((M*q+q)^2) r work ≤
      shiftTime F (linesSize n M q) (B+M+2) (eventWidth B M q) ((M*q+q)^2) (tileTime n w (M*q) q) ∧
    (∑ k ∈ T.live F H r, T.multiplicity F H k * fees k) = (∑ t ∈ origins H, fees (T.index t)) ∧
    ∀ t ∈ origins H, T.index t ∈ T.live F H r ∧
      serves (localSet (shiftAt s M t) q P) (R (T.index t)).val ∧
      ∀ V : Selection (M*q) q, serves (localSet (shiftAt s M t) q P) V →
        fees (T.index t) ≤ V.card := by
  intro T H R w fees work
  have hh : EdgeHeight E w := fun i v j => (he i v j).mono (by unfold w placeWidth; omega)
  refine ⟨(shift_budget F he hs r _ _ work ?_).2,T.price_live F H r fees,?_⟩
  · intro k hk
    have z := T.pick_spec F H (Finset.mem_filter.mp hk).2
    exact tile_time h cross hh (placed_bits hs z.1) hq _
  intro t ht
  have m := T.active_at F H r ht
  have z := T.pick_spec F H (Finset.mem_filter.mp m).2
  exact ⟨m,sweep_reuse h pr z.1 ht (frame_positive B M) hq z.2 cross hh (placed_bits hs z.1)⟩

end SmallCover.Draft.Reuse
