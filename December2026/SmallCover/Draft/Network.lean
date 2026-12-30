import SmallCover.Draft.Crossing

/-! Global mesh of Section 5. All faces are fixed by G, m and k. The
root grouping is performed only after a clique has been supplied. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh
open Set
set_option maxHeartbeats 1000000

open Gadgets
variable {G : ℤ → ℤ → Prop} {m k : ℕ}

def rows (m : ℤ) (i : Fin k) := frameMesh m (-o i) (span k+o i) (-o i) (o i) false
def cols (m : ℤ) (j : Fin k) := frameMesh m (-o j-20) (o j) (-o j-20) (span k+o j+20) true

def station (G : ℤ → ℤ → Prop) (m : ℤ) (i j : Fin k) :=
  rows m i ∪ cols m j ∪ crossing m (o j) (o i) (allowed G i j)

def network (G : ℤ → ℤ → Prop) (m k : ℕ) := ⋃ i : Fin k, ⋃ j : Fin k, station G m i j

def assignments (G : ℤ → ℤ → Prop) (k : ℕ) (hm : 4 ≤ m) : Policy m (blocks k) where
  big := by omega
  accepts x y := bounded m (blocks k) x y ∧ Served m (blocks k) x y (points G m k) ∧
    ∃ p : Fin k → ℤ, (∀ i, 1 ≤ p i ∧ p i ≤ m) ∧ (∀ i j, allowed G i j (p i) (p j)) ∧
      ∀ i j, tinted x y (o j) (o i) m (p i) (p j)
  bound h := h.1

theorem row_contact (m : ℤ) (i j : Fin k) : core m (o j,o i) ∈ rows m i := by
  have := limits i
  have := limits j
  exact frame_core m false (.inl ⟨by omega,by omega,.inr rfl⟩)

theorem col_contact (m : ℤ) (i j : Fin k) : core m (o j,o i) ∈ cols m j := by
  have := limits i
  have := limits j
  exact frame_core m true (.inr ⟨by omega,by omega,.inr rfl⟩)

theorem station_net (G : ℤ → ℤ → Prop) (hm : 4 ≤ m) (i j : Fin k) :
    Net (assignments G k hm) (station G m i j) := by
  let P := assignments G k hm
  have req : required P (points G m k) := fun _ _ h => h.2.1
  have ri : required P (rowPts m i) :=
    fun _ _ h z g => req h z (.inl (.inl (.inr (mem_iUnion.mpr ⟨i,g⟩))))
  have cj : required P (colPts m j) :=
    fun _ _ h z g => req h z (.inl (.inr (mem_iUnion.mpr ⟨j,g⟩)))
  have paths : required P (routes m (o j) (o i)) :=
    fun _ _ h z g => req h z (.inr (mem_iUnion₂.mpr ⟨i,j,.inl (.inr g)⟩))
  have test : compatibleTest P (o j) (o i) (allowed G i j) := by
    intro x y h
    obtain ⟨p,hp,good,w⟩ := h.2.2
    exact ⟨p i,p j,hp i,hp j,w i j,good i j⟩
  have rowN : Net P (rows m i) := frame_net (col:=false) (grid_row i) ri
  have colN : Net P (cols m j) := frame_net (col:=true) (grid_col j) cj
  have base := rowN.join colN (row_contact m i j) (col_contact m i j)
  apply base.join (a:=(o j+8,o i)) (crossing_net (grid_patch i j) test paths)
  · have := limits i
    have := limits j
    exact .inl (frame_core m false (.inl ⟨by omega,by omega,.inr rfl⟩))
  · simpa only [add_zero] using
      crossing_core m (o j) (o i) (allowed G i j) (u:=8) (v:=0) (by decide)

/-- The row with index i joins its stations. Any fixed column then
joins the rows. This proof is independent of whether G has a clique. -/
theorem network_net (G : ℤ → ℤ → Prop) (hm : 4 ≤ m) (hk : 0 < k) :
    Net (assignments G k hm) (network G m k) := by
  let u : Fin k := ⟨0,hk⟩
  letI : Nonempty (Fin k) := ⟨u⟩
  unfold network
  apply Net.star (a:=(o u,o u))
  · intro i
    exact Net.star (a:=(o u,o i)) (station_net G hm i) (fun _ => .inl (.inl (row_contact m i u)))
  · intro i
    exact mem_iUnion.mpr ⟨u,.inl (.inr (col_contact m u u))⟩

theorem network_core (G : ℤ → ℤ → Prop) (m : ℕ) (hk : 0 < k) :
    ∀ a ∈ blocks k, core m a ∈ network G m k := by
  let u : Fin k := ⟨0,hk⟩
  rintro ⟨x,y⟩ h
  apply mem_iUnion₂.mpr
  rcases (member x y).mp h with ⟨i,g⟩|⟨j,g⟩|⟨i,j,g⟩
  · exact ⟨i,u,.inl (.inl (frame_core m false g))⟩
  · exact ⟨u,j,.inl (.inr (frame_core m true g))⟩
  · refine ⟨i,j,.inr ?_⟩
    simpa only [add_sub_cancel] using crossing_core m (o j) (o i) (allowed G i j) g

theorem network_tiles (G : ℤ → ℤ → Prop) (hm : 4 ≤ m) (hk : 0 < k) :
    tiles (points G m k) ⊆ material (network G m k) := by
  let u : Fin k := ⟨0,hk⟩
  have sub (i j : Fin k) : station G m i j ⊆ network G m k :=
    fun _ g => mem_iUnion₂.mpr ⟨i,j,g⟩
  apply houses.tiles_subset
  rw [points,houses_union,houses_union,houses_union]
  refine ⟨⟨⟨?_,houses_all.mpr ?_⟩,houses_all.mpr ?_⟩,houses_all.mpr ?_⟩
  · rintro _ ⟨a,ha,s,t,c,rfl⟩ z hz
    have g := (core_facts (m:=m) (by omega) a).2.2 s t c
    exact mem_iUnion₂.mpr ⟨_,network_core G m hk _ ha,within_subset g hz⟩
  · intro i
    exact (frame_houses _ _ _ _ _ false).weaken (fun _ h => sub i u (.inl (.inl h)))
  · intro j
    exact (frame_houses _ _ _ _ _ true).weaken (fun _ h => sub u j (.inl (.inr h)))
  · intro i
    apply houses_all.mpr
    intro j
    exact (crossing_houses (m:=m) (by omega) _ _ _).weaken (fun _ h => sub i j (.inr h))

theorem network_plan (hm : 4 ≤ m) (hk : 0 < k) (c : Clique G m k) :
    meshPlan (len m) (material (network G m k)) (blocks k).card := by
  obtain ⟨p,x,y,hp,good,bound,cov,tint⟩ := canonical_mesh hm c
  exact (network_net G hm hk).assemble (network_core G m hk)
    (x:=x) (y:=y) ⟨bound,cov,p,hp,good,tint⟩

/-- Lemma 25 in mesh units. Every component of the plan is a finite
union of closed integral rectangles, allowing edges and vertices. -/
theorem complex (G : ℤ → ℤ → Prop) (hm : 4 ≤ m) (hk : 0 < k) :
    solid (network G m k) ∧ tiles (points G m k) ⊆ material (network G m k) ∧
    (Clique G m k → meshPlan (len m) (material (network G m k)) (blocks k).card) :=
  ⟨(network_net G hm hk).body,network_tiles G hm hk,network_plan hm hk⟩

def domain (G : ℤ → ℤ → Prop) (m k : ℕ) :=
  scaled (blocks k).card (material (network G m k))
def width (m k : ℕ) := side (len m) (blocks k).card

theorem network_equivalence (hm : 4 ≤ m) (hk : 0 < k) (ir : ∀ a, ¬G a a) :
    regularJob (domain G m k) ∧
    (jobs (width m k) (domain G m k) (blocks k).card ↔ Clique G m k) ∧
    (HasBoxes (width m k) (domain G m k) (blocks k).card ↔ Clique G m k) := by
  obtain ⟨⟨fin,ord,conn⟩,inc,plan⟩ := complex G hm hk
  exact polygon_transfer hm hk ir fin ord conn inc plan

theorem network_slits {n : ℕ} (hm : 4 ≤ m) (hk : 0 < k) (ir : ∀ a, ¬G a a)
    (a : Fin n → ℤ) (b t : Fin n → ℝ) :
    HasBoxes (width m k) (cut (domain G m k) (slits a b t)) (blocks k).card ↔ Clique G m k := by
  obtain ⟨fin,ord,_⟩ := (network_net G hm hk).body
  exact (slit_budget (budget_pos hk) fin ord a b t _ _).trans (network_equivalence hm hk ir).2.2

end SmallCover.Draft.Mesh
