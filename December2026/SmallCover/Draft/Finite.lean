import SmallCover.Draft.Instance

/-! The demand set is finite for each finite input, independently of
the existence of a clique. -/
noncomputable section
namespace SmallCover.Draft.Mesh
open Set
variable {m k : ℕ}

theorem finite_anchors (m : ℤ) (B : Finset Addr) : (anchors m B).Finite := by
  let C : Set ℤ := {mid m, m, len m-m-1}
  have h : C.Finite := by simp [C]
  apply (B.finite_toSet.biUnion (t:=fun a => (fun v : Addr => pt m a v.1 v.2) '' (C ×ˢ C))
    (fun _ _ => (h.prod h).image _)).subset
  rintro _ ⟨a,ha,u,v,hc,rfl⟩
  refine mem_iUnion₂.mpr ⟨a,ha,(u,v),?_,rfl⟩
  simp only [mem_prod, C, mem_insert_iff, mem_singleton_iff]
  unfold control at hc
  tauto

theorem finite_chain (m : ℤ) (f : ℤ → Addr) : (chain m f).Finite := by
  apply ((finite_Icc (-m) m).image f).subset
  rintro _ ⟨d,a,b,rfl⟩
  exact ⟨d,⟨a,b.le⟩,rfl⟩

theorem finite_band (l r : ℤ) (f : ℤ → Addr) : (band l r f).Finite := by
  apply ((finite_Icc l r).image f).subset
  rintro _ ⟨d,a,b,rfl⟩
  exact ⟨d,⟨a,b⟩,rfl⟩

theorem finite_hRun (m j l r : ℤ) : (hRun m j l r).Finite := by
  apply ((finite_Icc l r).biUnion (t:=fun i => chain m (hor m i j)) (fun _ _ => finite_chain ..)).subset
  rintro p ⟨i,a,b,h⟩
  exact mem_iUnion₂.mpr ⟨i,⟨a.le,b⟩,h⟩

theorem finite_vRun (m i l r : ℤ) : (vRun m i l r).Finite := by
  apply ((finite_Icc l r).biUnion (t:=fun j => chain m (ver m i j)) (fun _ _ => finite_chain ..)).subset
  rintro p ⟨j,a,b,h⟩
  exact mem_iUnion₂.mpr ⟨j,⟨a.le,b⟩,h⟩

theorem finite_loop (m l r b t : ℤ) (c : Bool) : (loopPts m l r b t c).Finite := by
  unfold loopPts up down
  repeat' first | apply Set.Finite.union | apply finite_chain | apply finite_hRun |
    apply finite_vRun | apply finite_singleton

theorem finite_routes (m a b : ℤ) : (routes m a b).Finite := by
  unfold routes up down
  repeat' first | apply Set.Finite.union | apply finite_chain | apply finite_hRun | apply finite_vRun

theorem finite_reads (m a b : ℤ) : (reads m a b).Finite := by
  unfold reads
  repeat' first | apply Set.Finite.union | apply finite_band | apply finite_singleton

theorem finite_demands (m a b : ℤ) (ok : ℤ → ℤ → Prop) : (demands m a b ok).Finite := by
  apply (((finite_Icc 1 m).prod (finite_Icc 1 m)).image
    (fun v : Addr => pt m (a+5,b+4) (-v.2) (-v.1))).subset
  rintro _ ⟨i,j,h1,h2,h3,h4,_,rfl⟩
  exact ⟨(i,j),⟨⟨h1,h2⟩,h3,h4⟩,rfl⟩

theorem finite_points (G : ℤ → ℤ → Prop) (m k : ℕ) : (points G m k).Finite := by
  unfold points rowPts colPts
  refine (((finite_anchors ..).union (finite_iUnion (fun _ => finite_loop ..))).union
    (finite_iUnion (fun _ => finite_loop ..))).union (finite_iUnion (fun i => finite_iUnion (fun j => ?_)))
  exact ((finite_reads ..).union (finite_routes ..)).union (finite_demands ..)
end SmallCover.Draft.Mesh
