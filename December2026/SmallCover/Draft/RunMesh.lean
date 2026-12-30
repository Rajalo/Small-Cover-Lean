import SmallCover.Draft.Connectors

/-! Finite straight runs, including the one-block case. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh
open Set
set_option maxHeartbeats 350000

variable {m : ℤ} {B : Finset Addr} {P : Policy m B} {l r i j : ℤ}
def runMesh (m l r : ℤ) (a : ℤ → Addr) (edge : ℤ → Set Rect) :=
  {core m (a l)} ∪ ⋃ n ∈ Ioc l r, edge n

theorem run_core {a : ℤ → Addr} {edge : ℤ → Set Rect}
    (right : ∀ n, core m (a n) ∈ edge n) (hl : l ≤ i) (hr : i ≤ r) :
    core m (a i) ∈ runMesh m l r a edge := by
  rcases hl.eq_or_lt with e|g
  · subst i; exact .inl rfl
  · exact .inr (mem_iUnion₂.mpr ⟨i,⟨g,hr⟩,right _⟩)

theorem run_net {a : ℤ → Addr} {edge : ℤ → Set Rect}
    (left : ∀ n, core m (a (n-1)) ∈ edge n) (right : ∀ n, core m (a n) ∈ edge n)
    (hl : a l ∈ B) (lr : l ≤ r) (step : ∀ n, l < n → n ≤ r → Net P (edge n)) :
    Net P (runMesh m l r a edge) := by
  revert step
  refine Int.le_induction (m:=l) (P:=fun r => (∀ n, l < n → n ≤ r → Net P (edge n)) → Net P (runMesh m l r a edge)) ?_ ?_ r lr
  · intro _
    have coreNet : Net P {core m (a l)} :=
      ⟨solid_one (core_facts P.big _).1,fun g => (own_core P.big (P.bound g) hl).support hl⟩
    simpa [runMesh] using coreNet
  · intro n hn ih step
    have inc : runMesh m l (n+1) a edge = runMesh m l n a edge ∪ edge (n+1) := by
      ext v
      simp only [runMesh,mem_union,mem_iUnion,exists_prop,mem_Ioc]
      constructor
      · rintro (h | ⟨w,⟨b,c⟩,g⟩)
        · exact .inl (.inl h)
        · by_cases e : w = n+1
          · subst w; exact .inr g
          exact .inl (.inr ⟨w,⟨b,by omega⟩,g⟩)
      · rintro ((h|⟨w,⟨b,c⟩,g⟩)|h)
        · exact .inl h
        · exact .inr ⟨w,⟨b,by omega⟩,g⟩
        · exact .inr ⟨n+1,⟨by omega,le_rfl⟩,h⟩
    rw [inc]
    exact (ih (fun j u v => step j u (by omega))).join (step (n+1) (by omega) le_rfl)
      (run_core right hn le_rfl) (by simpa only [add_sub_cancel_right] using left (n+1))

def alongX (m j l r : ℤ) := runMesh m l r (fun n => (n,j)) (fun n => east m n j)
def alongY (m i l r : ℤ) := runMesh m l r (fun n => (i,n)) (fun n => north m i n)

theorem alongX_core (m j : ℤ) (hl : l ≤ i) (hr : i ≤ r) :
    core m (i,j) ∈ alongX m j l r :=
  run_core (a:=fun n => (n,j)) (edge:=fun n => east m n j) (fun _ => strand_right ..) hl hr

theorem alongY_core (m i : ℤ) (hl : l ≤ j) (hr : j ≤ r) :
    core m (i,j) ∈ alongY m i l r :=
  run_core (a:=fun n => (i,n)) (edge:=fun n => north m i n) (fun _ => strand_right ..) hl hr

theorem alongX_net (lr : l ≤ r) (slot : H B j l r) (cov : required P (hRun m j l r)) :
    Net P (alongX m j l r) := by
  unfold alongX
  refine run_net (a:=fun n => (n,j)) (edge:=fun n => east m n j) (fun _ => strand_left ..) (fun _ => strand_right ..) (slot l le_rfl lr) lr ?_
  intro n hl hr
  apply east_net (slot (n-1) (by omega) (by omega)) (slot n hl.le hr)
  intro x y h
  exact (horizontal P.big (P.bound h) slot).mp (cov h) (n-1) n (by omega) (by omega) hr

theorem alongY_net (lr : l ≤ r) (slot : V B i l r) (cov : required P (vRun m i l r)) :
    Net P (alongY m i l r) := by
  unfold alongY
  refine run_net (a:=fun n => (i,n)) (edge:=fun n => north m i n) (fun _ => strand_left ..) (fun _ => strand_right ..) (slot l le_rfl lr) lr ?_
  intro n hl hr
  apply north_net (slot (n-1) (by omega) (by omega)) (slot n hl.le hr)
  intro x y h
  exact (vertical P.big (P.bound h) slot).mp (cov h) (n-1) n (by omega) (by omega) hr

theorem alongX_houses (m j l r : ℤ) : houses (alongX m j l r) (hRun m j l r) := by
  rintro _ ⟨i,hi,hr,d,hl,h,rfl⟩
  exact has_tile (.inr (mem_iUnion₂.mpr ⟨i,⟨hi,hr⟩,strand_tile _ _ _ _ hl h⟩))

theorem alongY_houses (m i l r : ℤ) : houses (alongY m i l r) (vRun m i l r) := by
  rintro _ ⟨j,hj,hr,d,hl,h,rfl⟩
  exact has_tile (.inr (mem_iUnion₂.mpr ⟨j,⟨hj,hr⟩,strand_tile _ _ _ _ hl h⟩))

end SmallCover.Draft.Mesh
