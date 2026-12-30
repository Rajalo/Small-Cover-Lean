import SmallCover.Draft.Channels
import SmallCover.Draft.GluedTester

/-! The finite material consisting of all mandatory tiles, every
block core and every fully attached tester. The unrestricted budget
is exact. No connectedness claim is made for the whole union. -/
noncomputable section
namespace SmallCover.Draft.Mesh
open Set Gadgets
variable {m k : ℕ} {G : ℤ → ℤ → Prop}

def faces (G : ℤ → ℤ → Prop) (m k : ℕ) :=
  tile '' points G m k ∪ core m '' (blocks k : Set Addr) ∪
    (⋃ i : Fin k, ⋃ j : Fin k, glued m (o j) (o i) (allowed G i j))

theorem faces_facts (hm : 4 ≤ m) (G : ℤ → ℤ → Prop) (k : ℕ) :
    (faces G m k).Finite ∧ ordered (faces G m k) ∧
    tiles (points G m k) ⊆ material (faces G m k) := by
  have big : 4 ≤ (m:ℤ) := by omega
  refine ⟨(((finite_points G m k).image tile).union ((blocks k).finite_toSet.image (core m))).union
    (finite_iUnion (fun i => finite_iUnion (fun j =>
      (glued_connected big (o j) (o i) (allowed G i j)).1.1))),?_,?_⟩
  · rintro r ((⟨z,_,rfl⟩|⟨z,_,rfl⟩)|g)
    · simp [tile]
    · exact (core_facts big z).1
    · obtain ⟨i,j,h⟩ := mem_iUnion₂.mp g
      exact (glued_connected big (o j) (o i) (allowed G i j)).1.2.1 r h
  · intro p hp
    obtain ⟨e,h,g⟩ := mem_iUnion₂.mp hp
    exact mem_iUnion₂.mpr ⟨e,.inl (.inl h),g⟩

theorem canonical_mesh (hm : 4 ≤ m) (c : Clique G m k) :
    ∃ (p : Fin k → ℤ) (x y : Signal),
    (∀ i, 1 ≤ p i ∧ p i ≤ m) ∧ (∀ i j, allowed G i j (p i) (p j)) ∧
    bounded m (blocks k) x y ∧ Served m (blocks k) x y (points G m k) ∧
    ∀ i j, tinted x y (o j) (o i) m (p i) (p j) := by
  obtain ⟨p,hp,_,adj⟩ := c
  have big : 4 ≤ (m:ℤ) := by omega
  obtain ⟨x,y,h,r,s,t⟩ := coloring big hp
  have good (i j : Fin k) : allowed G i j (p i) (p j) := by
    unfold allowed
    split
    · next e => rw [e]
    · next ne => exact adj i j ne
  refine ⟨p,x,y,hp,good,h,?_,t⟩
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
    exact ⟨union_iff.mp (read_complete big (hp i) (hp j) h (grid_patch i j) (t i j)),
      tester_complete big h (grid_patch i j) (t i j) (good i j)⟩

theorem faces_cover (hm : 4 ≤ m) (c : Clique G m k) :
    HasBoxes (len m) (material (faces G m k)) (blocks k).card := by
  have big : 4 ≤ (m:ℤ) := by omega
  obtain ⟨p,x,y,hp,good,h,served,paint⟩ := canonical_mesh hm c
  let u := fun a => realPt (place m x y a)
  have cover (w) (g : w ∈ material (faces G m k)) : ∃ a ∈ blocks k, Sq (len m) (u a) w := by
    obtain ⟨e,hf,he⟩ := mem_iUnion₂.mp g
    rcases hf with (⟨z,hz,rfl⟩|⟨a,ha,rfl⟩)|test
    · obtain ⟨a,ha,hit⟩ := served z hz
      have wt : Sq 1 (realPt z) w := by
        simp only [box,tile,mem_prod,mem_Icc,Int.cast_add,Int.cast_one] at he
        exact ⟨he.1.1,he.1.2,he.2⟩
      exact ⟨a,ha,whole_tile hit wt⟩
    · exact ⟨a,ha,face_square (within_subset (core_fits h ha) he)⟩
    · obtain ⟨i,j,t⟩ := mem_iUnion₂.mp test
      rw [glued_split (o j) (o i) (hp i) (hp j) (good i j)] at t
      obtain ⟨s,hs⟩ := mem_iUnion.mp t
      have pat := grid_patch i j
      have inside := (share_fits big (hp i) (hp j) pat h (paint i j) (allowed G i j) s).2.2
      refine ⟨testerBlock (o j) (o i) s,?_,face_square (inside (mem_iUnion₂.mpr ⟨e,hs,he⟩))⟩
      cases s
      · exact pat.on 4 3 (by decide)
      · exact pat.on 5 3 (by decide)
      · exact pat.on 4 4 (by decide)
      · exact pat.on 5 4 (by decide)
  let e : (blocks k) ≃ Fin (blocks k).card := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  refine ⟨fun j => u (e.symm j).val,?_⟩
  intro w g
  obtain ⟨a,ha,ha'⟩ := cover w g
  exact ⟨e ⟨a,ha⟩,by simpa using ha'⟩

theorem faces_layout (hm : 4 ≤ m) (ir : ∀ a, ¬G a a) :
    Layout G m k (blocks k).card (len m) (points G m k) (material (faces G m k)) := by
  have t := tile_layout (k:=k) hm ir
  exact ⟨t.decode,fun s => faces_cover hm ((pair_test G ir m k).mp s),
    fun z hz a b ha ha' hb hb' =>
      (faces_facts hm G k).2.2 (t.tiles z hz a b ha ha' hb hb')⟩

theorem faces_equivalence (hm : 4 ≤ m) (hk : 0 < k) (ir : ∀ a, ¬G a a) :
    HasBoxes (side (len m) (blocks k).card)
      (scaled (blocks k).card (material (faces G m k))) (blocks k).card ↔ Clique G m k :=
  transfer ir (budget_pos hk) (faces_layout hm ir)

theorem faces_slits {n : ℕ} (hm : 4 ≤ m) (hk : 0 < k) (ir : ∀ a, ¬G a a)
    (a : Fin n → ℤ) (b t : Fin n → ℝ) :
    HasBoxes (side (len m) (blocks k).card)
      (cut (scaled (blocks k).card (material (faces G m k))) (slits a b t)) (blocks k).card ↔
      Clique G m k := by
  obtain ⟨fin,ord,_⟩ := faces_facts hm G k
  exact (slit_budget (budget_pos hk) fin ord a b t _ _).trans (faces_equivalence hm hk ir)
end SmallCover.Draft.Mesh
