import SmallCover.Draft.Attachment

/-! Full tester with four arms. Neither the arm paths nor the
unassigned material depend on the selected allowed pair. -/
noncomputable section
namespace SmallCover.Draft.Mesh
open Set
variable {m a b p q : ℤ} {ok : ℤ → ℤ → Prop} {x y : Signal} {B : Finset Addr}

def branch (m a b : ℤ) (s : Bank) :=
  arm m (testerBlock a b s) (socket m a b s)
def glued (m a b : ℤ) (ok : ℤ → ℤ → Prop) :=
  testerMesh m a b ok ∪ ⋃ s, branch m a b s
def share (m a b p q : ℤ) (ok : ℤ → ℤ → Prop) (s : Bank) :=
  portion m a b p q ok s ∪ branch m a b s

theorem branch_contact (hm : 4 ≤ m) (a b : ℤ) (ok : ℤ → ℤ → Prop) (s : Bank) :
    solid (branch m a b s) ∧ realPt (socket m a b s) ∈ material (branch m a b s) ∧
      realPt (socket m a b s) ∈ material (testerMesh m a b ok) := by
  obtain ⟨h,_,c⟩ := arm_facts hm (testerBlock a b s) (socket m a b s)
  obtain ⟨_,sub,g⟩ := strip_valid (p:=1) (q:=1) (m:=m) a b (by omega) (by omega) s
  have v : valid (socket m a b s,socket m a b s) := ⟨le_rfl,le_rfl⟩
  exact ⟨h,c,mem_iUnion₂.mpr ⟨_,⟨v,within_trans g sub,.inl rfl⟩,corner_mem v⟩⟩

theorem four_banks (f : Bank → Set Rect) :
    (⋃ i, f i) = f .south ∪ f .east ∪ f .west ∪ f .north := by
  apply Subset.antisymm
  · apply iUnion_subset
    intro i
    cases i <;> intro z hz
    · exact .inl (.inl (.inl hz))
    · exact .inl (.inl (.inr hz))
    · exact .inl (.inr hz)
    · exact .inr hz
  · exact union_subset (union_subset (union_subset (subset_iUnion f _) (subset_iUnion f _))
      (subset_iUnion f _)) (subset_iUnion f _)

theorem glued_connected (hm : 4 ≤ m) (a b : ℤ) (ok : ℤ → ℤ → Prop) :
    solid (glued m a b ok) ∧ tiles (demands m a b ok) ⊆ material (glued m a b ok) := by
  obtain ⟨fin,ord,con,inc⟩ := tester_base hm a b ok
  have base : solid (testerMesh m a b ok) := ⟨fin,ord,con⟩
  constructor
  · rw [glued, four_banks,← union_assoc,← union_assoc,← union_assoc]
    obtain ⟨S,hs,gs⟩ := branch_contact hm a b ok .south
    obtain ⟨E,he,ge⟩ := branch_contact hm a b ok .east
    obtain ⟨W,hw,gw⟩ := branch_contact hm a b ok .west
    obtain ⟨N,hn,gn⟩ := branch_contact hm a b ok .north
    have A := solid_union base S gs hs
    have C := solid_union A E (by rw [material_union]; exact .inl ge) he
    have D := solid_union C W (by rw [material_union,material_union]; exact .inl (.inl gw)) hw
    exact solid_union D N (by rw [material_union,material_union,material_union]; exact .inl (.inl (.inl gn))) hn
  · rw [glued,material_union]
    exact inc.trans subset_union_left

theorem glued_split (a b : ℤ) (hp : 1 ≤ p ∧ p ≤ m) (hq : 1 ≤ q ∧ q ≤ m)
    (good : ok p q) :
    glued m a b ok = ⋃ s, share m a b p q ok s := by
  rw [glued,tester_split a b hp hq good]
  ext z
  simp only [share,mem_union,mem_iUnion]
  exact ⟨by rintro (⟨s,h⟩|⟨s,h⟩); exact ⟨s,.inl h⟩; exact ⟨s,.inr h⟩,
    by rintro ⟨s,h|h⟩; exact .inl ⟨s,h⟩; exact .inr ⟨s,h⟩⟩

theorem share_fits (hm : 4 ≤ m) (hp : 1 ≤ p ∧ p ≤ m) (hq : 1 ≤ q ∧ q ≤ m)
    (pat : Patch B a b) (h : bounded m B x y) (f : tinted x y a b m p q)
    (ok : ℤ → ℤ → Prop) (s : Bank) :
    solid (share m a b p q ok s) ∧
    realPt (center m (testerBlock a b s)) ∈ material (share m a b p q ok s) ∧
    material (share m a b p q ok s) ⊆ box (footprint m (place m x y (testerBlock a b s))) := by
  have on : testerBlock a b s ∈ B := by
    cases s
    · exact pat.on 4 3 (by decide)
    · exact pat.on 5 3 (by decide)
    · exact pat.on 4 4 (by decide)
    · exact pat.on 5 4 (by decide)
  obtain ⟨fin,ord,conn,v,fit⟩ := tester_portion hm hp hq f ok s
  obtain ⟨sol,root,edge⟩ := arm_facts hm (testerBlock a b s) (socket m a b s)
  have attach := within_trans (strip_valid a b hp hq s).2.2 (strip_fits hm hp hq f s)
  rw [share,material_union]
  exact ⟨solid_union ⟨fin,ord,conn⟩ sol v edge,.inr root,
    union_subset fit (arm_fits hm h on attach)⟩

theorem face_square {u : Addr} {w : Plane} (g : w ∈ box (footprint m u)) :
    Sq (len m) (realPt u) w := by
  simp only [box,footprint,mem_prod,mem_Icc,Int.cast_add] at g
  exact ⟨g.1.1,g.1.2,g.2⟩

def numberBank (i : Fin 4) :=
  if i.val = 0 then Bank.south else if i.val = 1 then Bank.east
  else if i.val = 2 then Bank.west else Bank.north

theorem branch_plan (hm : 4 ≤ m) (hp : 1 ≤ p ∧ p ≤ m) (hq : 1 ≤ q ∧ q ≤ m)
    (pat : Patch B a b) (h : bounded m B x y) (f : tinted x y a b m p q)
    (good : ok p q) : meshPlan (len m) (material (glued m a b ok)) 4 := by
  have onto (s : Bank) : ∃ i, numberBank i = s := by
    cases s
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  refine ⟨fun i => share m a b p q ok (numberBank i),?_,?_⟩
  · rw [glued_split a b hp hq good]
    ext w
    constructor
    · intro hw
      obtain ⟨i,g⟩ := mem_iUnion.mp hw
      obtain ⟨e,he,v⟩ := mem_iUnion₂.mp g
      exact mem_iUnion₂.mpr ⟨e,mem_iUnion.mpr ⟨numberBank i,he⟩,v⟩
    · intro hw
      obtain ⟨e,he,v⟩ := mem_iUnion₂.mp hw
      obtain ⟨s,hs⟩ := mem_iUnion.mp he
      obtain ⟨i,rfl⟩ := onto s
      exact mem_iUnion.mpr ⟨i,mem_iUnion₂.mpr ⟨e,hs,v⟩⟩
  · intro i
    obtain ⟨⟨fin,ord,conn⟩,_,fit⟩ := share_fits hm hp hq pat h f ok (numberBank i)
    exact ⟨fin,ord,conn,_,fun _ g => face_square (fit g)⟩
end SmallCover.Draft.Mesh
