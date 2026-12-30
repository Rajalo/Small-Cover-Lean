import SmallCover.Draft.RimLists

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Rim
set_option maxHeartbeats 2200000

open Set Bars Filter Topology
variable {F : List Rect} {i j : ℤ} {p : Plane}

variable {C : ℤ} (A : Grid F C) (x y : Point F C)

/-! Certificates for the serialized cycles after scaling. No graph,
rectangle list or auxiliary membership test is part of the query. -/

structure Outline where
  scale : ℤ
  loops : List (List Rect)
  deriving Repr

def pack (d : Drawing) {C : ℤ} (G : Grid d.faces C) : Outline :=
  ⟨d.denominator,emit G⟩

def trace (b : Outline) : Set Plane :=
  unitImage b.scale (⋃ L ∈ b.loops, ⋃ e ∈ L, side e.1 e.2)

def consecutive (L : List Rect) := ∀ i (h : i < L.length),
  (L[i]'h).2 = (L[(i+1) % L.length]'(Nat.mod_lt _ (by omega))).1

structure Honest (b : Outline) (P : Set Plane) : Prop where
  positive : 0 < b.scale
  exact : trace b = frontier P
  distinct : b.loops.Nodup
  simple : ∀ L ∈ b.loops, 3 ≤ L.length ∧ (L.map Prod.fst).Nodup ∧ consecutive L
  separate : ∀ L ∈ b.loops, ∀ M ∈ b.loops, ∀ e ∈ L, ∀ f ∈ M, ∀ p ∈ side e.1 e.2,
    p ∈ side f.1 f.2 → L = M ∧ (e = f ∨
      (e.2 = f.1 ∧ p = realPt f.1) ∨ (f.2 = e.1 ∧ p = realPt e.1))

theorem first_point : dart A x ∈ ringList A x :=
  List.mem_map_of_mem ((in_walk A x x).mpr .rfl)

theorem common (hx : x ∈ leaders A) (hy : y ∈ leaders A)
    (h : (cycles A).SameCycle x y) : x = y := by
  have a := (Finset.mem_filter.mp hx).2 y ((in_walk A x y).mpr h)
  have b := (Finset.mem_filter.mp hy).2 x ((in_walk A y x).mpr h.symm)
  exact Subtype.ext (toLex.injective (le_antisymm a b))

theorem distinct : (emit A).Nodup := by
  have n : (starts A).Nodup := by
    apply List.Nodup.filter
    apply List.Nodup.map _ board_nodup.attach
    exact fun _ _ h => Subtype.ext (congrArg (fun v : Point F C => v.val) h)
  refine List.Nodup.map_on ?_ n
  intro a ha b hb eq
  have m := first_point A a
  rw [eq] at m
  obtain ⟨t,h,w⟩ := (dart_list A b _).mp m
  have ta : t = a := Subtype.ext (congrArg Prod.fst w)
  rw [ta] at h
  apply common A a b _ _ h.symm <;> rw [← starts_set] <;> exact List.mem_toFinset.mpr (by assumption)

theorem simple_list :
    3 ≤ (ringList A x).length ∧ ((ringList A x).map Prod.fst).Nodup ∧ consecutive (ringList A x) := by
  refine ⟨by rw [ring_len]; exact not_short A x,?_,successor A x⟩
  rw [ringList,List.map_map]
  exact (no_repeat A x).map (fun _ _ h => Subtype.ext h)

theorem honest {d : Drawing} (G : Grid d.faces C) (hd : 0 < d.denominator) :
    Honest (pack d G) d.region := by
  refine ⟨hd,?_,distinct G,?_,?_⟩
  · change unitImage d.denominator (⋃ L ∈ emit G, ⋃ e ∈ L, side e.1 e.2) =
      frontier (unitImage d.denominator (region d.faces))
    rw [← cycle_boundary G]
    have h : (0:ℝ) < (d.denominator:ℝ)⁻¹ := by positivity
    exact (dilation h).image_frontier _
  · intro L m
    obtain ⟨t,_,rfl⟩ := (emitted G _).mp m
    exact simple_list G t
  intro L l M m e a f b z i j
  obtain ⟨u,hu,rfl⟩ := (emitted G _).mp l
  obtain ⟨v,hv,rfl⟩ := (emitted G _).mp m
  obtain ⟨s,hs,rfl⟩ := (dart_list G u _).mp a
  obtain ⟨t,ht,rfl⟩ := (dart_list G v _).mp b
  have eq := common G u v hu hv (hs.trans ((touch G s t i j).trans ht.symm))
  refine ⟨congrArg _ eq,?_⟩
  rcases shared G s t i j with h|⟨h,g⟩|⟨h,g⟩
  · exact .inl (congrArg _ h)
  · exact .inr (.inl ⟨congrArg Subtype.val h,g⟩)
  · exact .inr (.inr ⟨congrArg Subtype.val h,g⟩)

theorem unique_loop {d : Drawing} (G : Grid d.faces C) (hd : 0 < d.denominator)
    (s : simple d.region) : (pack d G).loops.length = 1 := by
  have h : (0:ℝ) < (d.denominator:ℝ)⁻¹ := by positivity
  apply cycle_count G
  apply (dilation h).isConnected_image.mp
  rw [(dilation h).image_frontier]
  exact s.2

end SmallCover.Draft.Mesh.Rim

