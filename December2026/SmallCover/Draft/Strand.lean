import SmallCover.Draft.Assembly

/-! A strand consists of a chain of closed tiles and two fixed arms.
A placement chooses a split index. Both half-chains remain attached,
including when one of them has no tiles. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh
open Set
set_option maxHeartbeats 1000000
variable {m : ℤ} {B : Finset Addr} {P : Policy m B} {x y : Signal}
variable {a b : Addr} {l r : ℤ} {f v : ℤ → Addr}

def pathTiles (l r : ℤ) (f : ℤ → Addr) := (fun i => tile (f i)) '' Ico l r

def through (f v : ℤ → Addr) :=
  ∀ i, realPt (v i) ∈ box (tile (f i)) ∧ realPt (v (i+1)) ∈ box (tile (f i))

theorem through_of {f v : ℤ → Addr}
    (h : ∀ i, withinBox (v i,v i) (tile (f i)) ∧
      withinBox (v (i+1),v (i+1)) (tile (f i))) : through f v := by
  have mem (z : Addr) : realPt z ∈ box (z,z) := corner_mem (e:=(z,z)) ⟨le_rfl,le_rfl⟩
  exact fun i => ⟨within_subset (h i).1 (mem _),within_subset (h i).2 (mem _)⟩

theorem path_split {t : ℤ} (hl : l ≤ t) (hr : t ≤ r) (f : ℤ → Addr) :
    pathTiles l r f = pathTiles l t f ∪ pathTiles t r f := by
  have eq : Ico l r = Ico l t ∪ Ico t r := by
    ext i; simp only [mem_union,mem_Ico]; omega
  unfold pathTiles
  rw [eq,image_union]

theorem path_one (n : ℤ) (f : ℤ → Addr) : pathTiles n (n+1) f = {tile (f n)} := by
  have eq : Ico n (n+1) = {n} := by
    ext i; simp only [mem_Ico,mem_singleton_iff]; omega
  rw [pathTiles,eq,image_singleton]

theorem tile_solid (p : Addr) : solid {tile p} := solid_one (by simp [valid,tile])

theorem push_right {S : Set Rect} (hs : solid S) (start : realPt (v l) ∈ material S)
    (path : through f v) (h : l ≤ r) :
    solid (S ∪ pathTiles l r f) ∧ realPt (v r) ∈ material (S ∪ pathTiles l r f) := by
  refine Int.le_induction (m:=l) (P:=fun r => solid (S ∪ pathTiles l r f) ∧ realPt (v r) ∈ material (S ∪ pathTiles l r f)) ?_ ?_ r h
  · simpa [pathTiles] using And.intro hs start
  · intro n hn ih
    rw [path_split hn (show n ≤ n+1 by omega),path_one,← union_assoc]
    refine ⟨solid_union ih.1 (tile_solid _) ih.2 (by rw [one_face]; exact (path n).1),?_⟩
    rw [material_union,one_face]
    exact .inr (path n).2

theorem push_left {S : Set Rect} (hs : solid S) (start : realPt (v r) ∈ material S)
    (path : through f v) (h : l ≤ r) :
    solid (S ∪ pathTiles l r f) ∧ realPt (v l) ∈ material (S ∪ pathTiles l r f) := by
  refine Int.le_induction_down (m:=r) (P:=fun l => solid (S ∪ pathTiles l r f) ∧ realPt (v l) ∈ material (S ∪ pathTiles l r f)) ?_ ?_ l h
  · simpa [pathTiles] using And.intro hs start
  · intro n hn ih
    have eq : pathTiles (n-1) n f = {tile (f (n-1))} := by
      simpa only [sub_add_cancel] using path_one (n-1) f
    rw [path_split (show n-1 ≤ n by omega) hn,eq,union_comm {_},← union_assoc]
    have a := path (n-1)
    rw [sub_add_cancel] at a
    refine ⟨solid_union ih.1 (tile_solid _) ih.2 (by rw [one_face]; exact a.2),?_⟩
    rw [material_union,one_face]
    exact .inr a.1

def strand (m : ℤ) (a b : Addr) (l r : ℤ) (f v : ℤ → Addr) :=
  arm m a (v l) ∪ pathTiles l r f ∪ arm m b (v r)

theorem strand_left (m : ℤ) (a b : Addr) (l r : ℤ) (f v : ℤ → Addr) :
    core m a ∈ strand m a b l r f v := .inl (.inl (.inl rfl))
theorem strand_right (m : ℤ) (a b : Addr) (l r : ℤ) (f v : ℤ → Addr) :
    core m b ∈ strand m a b l r f v := .inr (.inl rfl)
theorem strand_tile (m : ℤ) (a b : Addr) (v : ℤ → Addr) {d : ℤ}
    (hl : l ≤ d) (hr : d < r) :
    tile (f d) ∈ strand m a b l r f v := .inl (.inr ⟨d,⟨hl,hr⟩,rfl⟩)

def fitsPoint (m : ℤ) (x y : Signal) (a z : Addr) :=
  withinBox (z,z) (footprint m (place m x y a))
def fitsTile (m : ℤ) (x y : Signal) (a z : Addr) :=
  withinBox (tile z) (footprint m (place m x y a))

structure SplitAt (m : ℤ) (x y : Signal) (a b : Addr) (l r : ℤ) (f v : ℤ → Addr) (t : ℤ) : Prop where
  low : l ≤ t
  high : t ≤ r
  first : fitsPoint m x y a (v l)
  last : fitsPoint m x y b (v r)
  front : ∀ d, l ≤ d → d < t → fitsTile m x y a (f d)
  back : ∀ d, t ≤ d → d < r → fitsTile m x y b (f d)

theorem part_fits (hm : 4 ≤ m) (h : bounded m B x y) (ha : a ∈ B) {u : Addr}
    (g : fitsPoint m x y a u) (w : ∀ d, l ≤ d → d < r → fitsTile m x y a (f d))
    (s : solid (arm m a u ∪ pathTiles l r f)) :
    rooted m x y a (arm m a u ∪ pathTiles l r f) := by
  refine ⟨s,?_,?_⟩
  · rw [material_union]
    exact .inl (arm_facts hm a u).2.1
  rw [material_union]
  refine union_subset (arm_fits hm h ha g) ?_
  intro z hz
  obtain ⟨_,⟨d,hd,rfl⟩,hw⟩ := mem_iUnion₂.mp hz
  exact within_subset (w d hd.1 hd.2) hw

theorem strand_net (ha : a ∈ B) (hb : b ∈ B) (lr : l ≤ r) (path : through f v)
    (chooseSplit : ∀ x y, P.accepts x y → ∃ t, SplitAt m x y a b l r f v t) :
    Net P (strand m a b l r f v) := by
  obtain ⟨A,_,first⟩ := arm_facts P.big a (v l)
  obtain ⟨C,_,last⟩ := arm_facts P.big b (v r)
  obtain ⟨body,contact⟩ := push_right A first path lr
  refine ⟨solid_union body C contact last,?_⟩
  intro x y h
  obtain ⟨t,s⟩ := chooseSplit x y h
  have u := part_fits P.big (P.bound h) ha s.first s.front (push_right A first path s.low).1
  have w := part_fits P.big (P.bound h) hb s.last s.back (push_left C last path s.high).1
  unfold strand
  rw [path_split s.low s.high,← union_assoc,union_assoc (_ ∪ _),union_comm (pathTiles t r f)]
  exact (u.support ha).union (w.support hb)

end SmallCover.Draft.Mesh
