import SmallCover.Draft.Coloring
import SmallCover.Draft.Readouts

/-! Section 5, up to and including the point instance. This equivalence
takes no assumption on occupancy, snapping, routes, or consistency. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh
open Gadgets
variable {m k : ℕ} {G : ℤ → ℤ → Prop}

def rowPts (m : ℤ) (i : Fin k) :=
  loopPts m (-o i) (span k+o i) (-o i) (o i) false
def colPts (m : ℤ) (j : Fin k) :=
  loopPts m (-o j-20) (o j) (-o j-20) (span k+o j+20) true

def points (G : ℤ → ℤ → Prop) (m k : ℕ) : Set Addr :=
  anchors m (blocks k) ∪ (⋃ i : Fin k, rowPts m i) ∪ (⋃ j : Fin k, colPts m j) ∪
  (⋃ i : Fin k, ⋃ j : Fin k, ((reads m (o j) (o i) ∪ routes m (o j) (o i)) ∪
    demands m (o j) (o i) (allowed G i j)))

theorem all_iff {I : Type} {f : I → Set Addr} {x y : Signal} {B : Finset Addr} {n : ℤ} :
    Served n B x y (⋃ i, f i) ↔ ∀ i, Served n B x y (f i) := by
  refine ⟨fun h i p hp => h p (Set.mem_iUnion.mpr ⟨i,hp⟩),?_⟩
  intro h p hp
  obtain ⟨i,g⟩ := Set.mem_iUnion.mp hp
  exact h i p g

theorem decode (hm : 4 ≤ m) {K : ℕ} (hk : K ≤ (blocks k).card)
    (c : PointCover m K (points G m k)) : K = (blocks k).card ∧ System G m k := by
  have big : 4 ≤ (m : ℤ) := by omega
  have inc : anchors m (blocks k) ⊆ points G m k :=
    fun _ h => .inl (.inl (.inl h))
  obtain ⟨e,x,y,h,cov,_⟩ := anchoring big inc hk c
  change Served m (blocks k) x y (points G m k) at cov
  simp only [points,union_iff,all_iff] at cov
  obtain ⟨⟨⟨_,r⟩,s⟩,t⟩ := cov
  choose p pl pu pr prRight using fun i => loop_sound big h (grid_row i) (col:=false) (r i)
  choose q ql qu qsTop qs using fun j => loop_sound big h (grid_col j) (col:=true) (s j)
  refine ⟨e,p,q,fun i j => sample x y (o j) (o i),fun i => ⟨pl i,pu i⟩,fun j => ⟨ql j,qu j⟩,?_,?_⟩
  · intro i j
    have := limits i
    have := limits j
    exact read_sound big h (grid_patch i j) (pl i) (ql j)
      (pr i (o j+8) (by omega) (by omega))
      (qs j (o i+8) (by omega) (by omega)) (union_iff.mpr (t i j).1)
  · exact fun i j => tester_sound big h (t i j).2

theorem realize_points (hm : 4 ≤ m) (c : Clique G m k) :
    ∃ x y, bounded m (blocks k) x y ∧ Served m (blocks k) x y (points G m k) := by
  obtain ⟨p,hp,_,adj⟩ := c
  have big : 4 ≤ (m : ℤ) := by omega
  obtain ⟨x,y,h,r,s,t⟩ := coloring big hp
  refine ⟨x,y,h,?_⟩
  simp only [points,union_iff,all_iff]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · rintro _ ⟨a,ha,u,v,hc,rfl⟩
    exact ⟨a,ha,own big h a ha u v hc⟩
  · intro i
    have := hp i
    exact loop_complete big h (grid_row i) (col:=false) (p:=p i) (by simp; omega) (r i)
  · intro j
    have := hp j
    exact loop_complete big h (grid_col j) (col:=true) (p:=-p j) (by simp; omega) (s j)
  · intro i j
    refine ⟨union_iff.mp (read_complete big (hp i) (hp j) h (grid_patch i j) (t i j)),
      tester_complete big h (grid_patch i j) (t i j) ?_⟩
    unfold allowed
    split
    · next he => rw [he]
    · next ne => exact adj i j ne

theorem point_equivalence (hm : 4 ≤ m) (ir : ∀ a, ¬G a a) :
    PointCover m (blocks k).card (points G m k) ↔ Clique G m k :=
  ⟨fun hc => (pair_test G ir m k).mp (decode hm le_rfl hc).2,fun c => by
    obtain ⟨x,y,_,h⟩ := realize_points hm c
    exact encode (x:=x) (y:=y) h⟩

theorem point_budget (hm : 4 ≤ m) (ir : ∀ a, ¬G a a) :
    (∃ K ≤ (blocks k).card, PointCover m K (points G m k)) ↔ Clique G m k :=
  ⟨by
    rintro ⟨K,hK,h⟩
    exact (pair_test G ir m k).mp (decode hm hK h).2,
   fun c => ⟨_,le_rfl,(point_equivalence hm ir).mpr c⟩⟩
end SmallCover.Draft.Mesh
