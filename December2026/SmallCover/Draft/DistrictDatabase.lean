import SmallCover.Draft.DistrictFlags

/-! The mask table is a faithful representation of the geometric candidate universe. Closed components are compared on all strata. This also identifies coincident candidates across different placements. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Grid
set_option maxHeartbeats 2200000

open Set Exchange Finset
namespace DistrictData
variable {t m N q : ℕ} {P : Set XY} {A : DistrictData t m} (G : A.Geometry P N q)
abbrev Job (P : Set XY) (N q : ℕ) := Local P (district N) q

def code (G : A.Geometry P N q) (u : Job P N q) : Mask t :=
  fun i => decide (G.D.base i ∈ u.val)

theorem start_rep (u : Job P N q) :
    ∃ s ∈ A.starts, u.val = region P q (G.z s.1) (G.D.base s.2) := by
  obtain ⟨w,a,x,b,e⟩ := u.property
  obtain ⟨z,rfl⟩ := G.found w a
  obtain ⟨i,g⟩ := G.D.cover x
  have alive := (alive_iff G z i x g).mpr b
  refine ⟨(z,i),mem_filter.mpr ⟨mem_univ _,(usable_iff G z).mpr a,alive⟩,e.trans ?_⟩
  have sub := active_cells G z i ⟨x,g,b⟩
  have r := (G.poly i).isPreconnected.subset_connectedComponentIn g sub (G.D.base_mem i)
  exact congrArg closure (connectedComponentIn_eq r)

theorem code_iff (u : Job P N q) (i) (x) (hx : x ∈ G.D.region i) :
    code G u i = true ↔ x ∈ u.val := by
  obtain ⟨s,a,b⟩ := start_rep G u
  rw [code,decide_eq_true_eq,b,← bits_iff G a i x hx,← bits_iff G a i _ (G.D.base_mem i)]

theorem code_injective : Function.Injective (code G) := by
  intro u v e
  apply Subtype.ext
  ext x
  obtain ⟨i,g⟩ := G.D.cover x
  rw [← code_iff G u _ _ g,← code_iff G v _ _ g,e]

theorem code_image (b : Mask t) :
    b ∈ A.masks ↔ ∃ u : Job P N q, code G u = b := by
  constructor
  · intro h
    obtain ⟨s,g,rfl⟩ := mem_image.mp h
    obtain ⟨_,v,w⟩ := mem_filter.mp g
    have a : region P q (G.z s.1) (G.D.base s.2) ∈ pieces P q (district N) :=
      ⟨_,(usable_iff G _).mp v,_,(alive_iff G _ _ _ (G.D.base_mem s.2)).mp w,rfl⟩
    refine ⟨⟨_,a⟩,?_⟩
    funext i
    apply Bool.eq_iff_iff.mpr
    exact (code_iff G _ _ _ (G.D.base_mem i)).trans (bits_iff G g _ _ (G.D.base_mem i)).symm
  rintro ⟨u,rfl⟩
  obtain ⟨s,g,e⟩ := start_rep G u
  refine mem_image.mpr ⟨s,g,?_⟩
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [bits_iff G g i _ (G.D.base_mem i),code_iff G u i _ (G.D.base_mem i),e]

variable [Fintype (Job P N q)]
theorem mask_table :
    Finset.univ.image (code G) = A.masks := by
  ext b; simp [code_image G b]
theorem tuple_at (i) (x) (g : x ∈ G.D.region i) :
    (atPoint (fun u : Job P N q => u.val) x).image (code G) = A.tuple i := by
  ext b
  change b ∈ (Finset.univ.filter fun u : Job P N q => x ∈ u.val).image (code G) ↔ _
  rw [Finset.mem_image,tuple,mem_filter,code_image G]
  constructor
  · rintro ⟨u,h,rfl⟩
    exact ⟨⟨u,rfl⟩,(code_iff G u _ _ g).mpr (mem_filter.mp h).2⟩
  rintro ⟨⟨u,rfl⟩,h⟩
  exact ⟨u,mem_filter.mpr ⟨mem_univ _,(code_iff G u _ _ g).mp h⟩,rfl⟩

theorem tuple_table :
    (fun s => Finset.image (code G) s) '' rows P (district N) q = (↑A.tuples : Set _) := by
  ext F
  constructor
  · rintro ⟨_,⟨x,h,rfl⟩,rfl⟩
    obtain ⟨i,g⟩ := G.D.cover x
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(testCell_iff G _ _ g).mpr h⟩,
      (tuple_at G i x g).symm⟩
  intro h
  obtain ⟨i,a,rfl⟩ := Finset.mem_image.mp h
  have m := G.D.base_mem i
  exact ⟨_,⟨_,(testCell_iff G _ _ m).mp (Finset.mem_filter.mp a).2,rfl⟩,tuple_at G i _ m⟩
end DistrictData

end SmallCover.Draft.Grid
