import SmallCover.Draft.Windows
/-! The actual placement/component frequency, including coincident regions,
and the count of occupied open voxels. All coordinates are in mesh units. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Grid
variable {d b : ℕ} {P A : Set (Pt d)} {k z : Index d} {x y : Pt d}

theorem voxel_floor (hx : x ∈ win 0 k) : low x = k ∧ x ∈ off d := by
  have h (i : Fin d) : (k i : ℝ) < x i ∧ x i < k i + (1:ℝ) := by simpa using hx i
  have e (i : Fin d) : ⌊x i⌋ = k i := Int.floor_eq_iff.mpr ⟨(h i).1.le,(h i).2⟩
  exact ⟨funext e,fun i => by rw [e]; exact (h i).1⟩

theorem voxel_inside (hx : x ∈ win 0 k) (hw : x ∈ win b z) : win 0 k ⊆ win b z := by
  intro v hv
  obtain ⟨j,hj⟩ := (placements (voxel_floor hx).2 z).mp hw
  refine (placements (voxel_floor hv).2 z).mpr ⟨j,?_⟩
  have eq := (voxel_floor hv).1.trans (voxel_floor hx).1.symm
  have e : pos v j = pos x j := by
    funext i
    exact congrArg (fun w : ℤ => w - (j i).val) (congrFun eq i)
  exact e.trans hj

theorem base_off_window (hx : x ∈ off d) (h : x ∈ region P b z y) : x ∈ win b z := by
  have sub : connectedComponentIn (interior P ∩ win b z) y ⊆
      box (fun i => (z i : ℝ)) ((b:ℝ)+1) := by
    intro v hv i
    have hwin : v ∈ win b z := (connectedComponentIn_subset _ _ hv).2
    exact ⟨(hwin i).1.le,by linarith [(hwin i).2]⟩
  have hb := closure_minimal sub (box_closed _ _) h
  intro i
  have h₁ := Int.le_floor.mpr (hb i).1
  have h₂ : (z i:ℝ) ≤ ⌊x i⌋ := by exact_mod_cast h₁
  have h₃ : ⌊x i⌋ < z i + (b:ℤ) + 1 := by
    have h' : (⌊x i⌋:ℝ) < z i + (b:ℝ) + 1 := by linarith [hx i,(hb i).2]
    exact_mod_cast h'
  exact ⟨h₂.trans_lt (hx i),by simpa using Int.floor_lt.mp h₃⟩

theorem same_region (hx : x ∈ interior P ∩ off d) (h : x ∈ region P b z y) :
    region P b z y = region P b z x := by
  have hw := base_off_window hx.2 h
  have ho : IsOpen (connectedComponentIn (interior P ∩ win b z) x) :=
    (isOpen_interior.inter (win_open b z)).connectedComponentIn
  obtain ⟨w,hwx,hwy⟩ := mem_closure_iff.mp h _ ho (mem_connectedComponentIn ⟨hx.1,hw⟩)
  exact congrArg closure ((connectedComponentIn_eq hwy).trans (connectedComponentIn_eq hwx).symm)

def incident (P : Set (Pt d)) (b : ℕ) (A : Set (Pt d)) :
    Set (Index d × Set (Pt d)) := {p | ∃ y ∈ interior P ∩ win b p.1,
      p.2 = region P b p.1 y ∧ A ⊆ p.2}

theorem atom_count (b : ℕ) (hc : IsConnected A) (ha : A ⊆ interior P ∩ win 0 k) :
    (incident P b A).ncard = (b+1)^d := by
  obtain ⟨x,hx⟩ := hc.nonempty
  obtain ⟨hp,hv⟩ := ha hx
  have offx := (voxel_floor hv).2
  let f := fun z : Index d => (z,region P b z x)
  have he : incident P b A = f '' {z | x ∈ win b z} := by
    ext p
    constructor
    · rintro ⟨y,_,eq,sub⟩
      have h : x ∈ region P b p.1 y := eq ▸ sub hx
      refine ⟨p.1, base_off_window offx h, Prod.ext rfl ?_⟩
      exact (eq.trans (same_region ⟨hp,offx⟩ h)).symm
    · rintro ⟨z,hz,rfl⟩
      have hsub : A ⊆ interior P ∩ win b z := fun w hw =>
        ⟨(ha hw).1,voxel_inside hv hz (ha hw).2⟩
      exact ⟨x,hsub hx,rfl,(hc.isPreconnected.subset_connectedComponentIn hx hsub).trans
        subset_closure⟩
  rw [he,Set.ncard_image_of_injective _ (show Function.Injective f from
    fun _ _ h => congrArg Prod.fst h),placement_count b offx]

theorem atom_charge {O : Finset (Set (Pt d))} (old : ∀ B ∈ O, Good P b B)
    (cov : P ⊆ covered O) :
    ∃ T : Finset (Set (Pt d)), T.card ≤ O.card ∧
      ∀ (k : Index d) (A : Set (Pt d)), IsConnected A → A ⊆ interior P ∩ win 0 k →
        ∃ z B, B ∈ T ∧ (z,B) ∈ incident P b A := by
  choose R hR using fun B : O => rounded_job (old _ B.property)
  refine ⟨Finset.univ.image R,Finset.card_image_le.trans (by simp),?_⟩
  intro k A hc ha
  obtain ⟨x,hx⟩ := hc.nonempty
  obtain ⟨hp,hv⟩ := ha hx
  have ho := (voxel_floor hv).2
  obtain ⟨V,hV,hit⟩ := Set.mem_iUnion₂.mp (cov (interior_subset hp))
  let v : O := ⟨V,hV⟩
  obtain ⟨j,_,eq⟩ := Finset.mem_image.mp ((hR v).2 x hit ⟨hp,ho⟩)
  have hwin : x ∈ win b (pos x j) := (placements ho _).mpr ⟨j,rfl⟩
  have sub : A ⊆ interior P ∩ win b (pos x j) := fun _ h =>
    ⟨(ha h).1,voxel_inside hv hwin (ha h).2⟩
  refine ⟨pos x j,R v,Finset.mem_image_of_mem _ (Finset.mem_univ _),
    x,sub hx,eq.symm,?_⟩
  rw [← eq]
  exact (hc.isPreconnected.subset_connectedComponentIn hx sub).trans subset_closure

theorem voxel_count {I : Type} (O : Finset I) (a : I → Pt d)
    (cov : ∀ x ∈ interior P, ∃ i ∈ O, x ∈ box (a i) b) :
    {k : Index d | (interior P ∩ win 0 k).Nonempty}.Finite ∧
    {k : Index d | (interior P ∩ win 0 k).Nonempty}.ncard ≤ (b+1)^d*O.card := by
  let F (i : I) (j : Fin d → Fin (b+1)) : Index d := fun t => ⌊a i t⌋ + (j t).val
  let S (i : I) := Finset.univ.image (F i)
  have hS (i : I) : (S i).card ≤ (b+1)^d := Finset.card_image_le.trans
    (by simp [Fintype.card_fun])
  have sub : {k : Index d | (interior P ∩ win 0 k).Nonempty} ⊆
      (↑(O.biUnion S) : Set (Index d)) := by
    rintro k ⟨x,hp,hv⟩
    obtain ⟨i,hi,hx⟩ := cov x hp
    have bound (t : Fin d) : ⌊a i t⌋ ≤ k t ∧ k t ≤ ⌊a i t⌋+(b:ℤ) := by
      have eq : ⌊x t⌋ = k t := congrFun (voxel_floor hv).1 t
      rw [← eq]
      refine ⟨Int.floor_mono (hx t).1,?_⟩
      have h : ⌊x t⌋ < ⌊a i t⌋+(b:ℤ)+1 := Int.floor_lt.mpr (by
        push_cast; linarith [(hx t).2,Int.lt_floor_add_one (a i t)])
      omega
    let j (t : Fin d) : Fin (b+1) := ⟨(k t - ⌊a i t⌋).toNat,by have := bound t; omega⟩
    refine Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,?_⟩⟩
    funext t
    have := bound t
    simp only [F,j]
    omega
  refine ⟨(Finset.finite_toSet _).subset sub,?_⟩
  refine (Set.ncard_le_ncard sub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_Finset]
  apply Finset.card_biUnion_le.trans
  exact (Finset.sum_le_sum (s:=O) fun i _ => hS i).trans (by simp [Nat.mul_comm])
end SmallCover.Draft.Grid
