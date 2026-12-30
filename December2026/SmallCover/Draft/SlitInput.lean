import SmallCover.Draft.SlitLocal
import SmallCover.Draft.BarNormalize

/-! An integral vertical subdivision need not satisfy global general
position. Only disjointness within individual columns is needed. The
subdivision is constructed here for any finite list of positive boxes. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Surgery
open Set Filter Topology
set_option maxHeartbeats 2800000

open Bars

structure Vertical (F : Set Bar) : Prop where
  fin : F.Finite
  pos : ∀ a ∈ F, a.bot < a.top
  gap : ∀ a ∈ F, ∀ b ∈ F, a.col = b.col → overlap a b → a = b

variable {F : Set Bar} {a : Bar} {p : Plane}

theorem vertical_input {L : List Rect} (pos : positive (entries L)) :
    Vertical (entries (strips L)) ∧ unionOf (entries (strips L)) = material (entries L) := by
  have mem (a : Bar) : a ∈ raw (entries L) ↔ ∃ e ∈ entries L, ∃ i ∈ Icc e.1.1 (e.2.1-1),
      Bar.mk i e.1.2 e.2.2 = a := by simp only [raw,mem_iUnion,exists_prop,mem_image]
  have start : ∀ a ∈ L.flatMap verticals, a.bot < a.top := by
    intro z hz
    change z ∈ entries (L.flatMap verticals) at hz
    rw [scan_raw] at hz
    obtain ⟨e,he,_,_,rfl⟩ := (mem z).mp hz
    exact (pos _ he).2
  have ends : ∀ a ∈ strips L, a.bot < a.top := by
    apply normalize_all (fun a => a.bot < a.top) _ start
    exact fun _ _ _ g _ => lt_of_le_of_lt (min_le_left ..) (g.trans_le (le_max_left ..))
  refine ⟨⟨List.finite_toSet _,ends,?_⟩,?_⟩
  · intro a ha b hb g t
    exact pairs_equal (normalized_pairs (L.flatMap verticals)) ha hb
      ⟨g,t,(ends a ha).le,(ends b hb).le⟩
  rw [strips,normalize_area,scan_raw]
  ext p
  constructor
  · intro hp
    obtain ⟨z,hz,g⟩ := mem_iUnion₂.mp hp
    obtain ⟨e,he,i,h,rfl⟩ := (mem z).mp hz
    have r : (i:ℝ)+1 ≤ e.2.1 := by exact_mod_cast (show i+1 ≤ e.2.1 by have := h.2; omega)
    exact mem_iUnion₂.mpr ⟨e,he,⟨(Int.cast_le.mpr h.1).trans g.1.1,g.1.2.trans r⟩,g.2⟩
  intro hp
  obtain ⟨e,he,g⟩ := mem_iUnion₂.mp hp
  obtain ⟨i,x,y,l,r⟩ := integer_column (pos e he).1 g.1
  exact mem_iUnion₂.mpr ⟨_,(mem _).mpr ⟨e,he,i,⟨l,by omega⟩,rfl⟩,⟨x,y⟩,g.2⟩

def inBar (a : Bar) (p : Plane) :=
  ((a.col:ℝ) < p.1 ∧ p.1 < a.col + (1:ℝ)) ∧ (a.bot:ℝ) ≤ p.2 ∧ p.2 ≤ a.top

theorem Vertical.near_bar (h : Vertical F) (ha : a ∈ F) (w : inBar a p) :
    Near p (unionOf F) (full a) := by
  let B := ⋃ z ∈ F \ {a}, full z
  have cl : IsClosed B := (h.fin.diff).isClosed_biUnion (fun _ _ => plate_closed)
  have off : p ∉ B := by
    intro hit
    obtain ⟨z,⟨hz,ne⟩,u⟩ := mem_iUnion₂.mp hit
    have lo : z.col < a.col+1 := by exact_mod_cast (lt_of_le_of_lt u.1.1 w.1.2)
    have hi : a.col < z.col+1 := by exact_mod_cast (lt_of_lt_of_le w.1.1 u.1.2)
    have int : overlap z a := ⟨Int.cast_le.mp (u.2.1.trans w.2.2),Int.cast_le.mp (w.2.1.trans u.2.2)⟩
    exact ne (h.gap z hz a ha (by omega) int)
  filter_upwards [cl.isOpen_compl.mem_nhds off] with q miss
  refine ⟨?_,fun u => mem_iUnion₂.mpr ⟨a,ha,u⟩⟩
  intro g
  obtain ⟨z,hz,v⟩ := mem_iUnion₂.mp g
  by_cases eq : z = a
  · exact eq ▸ v
  exact False.elim (miss (mem_iUnion₂.mpr ⟨z,⟨hz,eq⟩,v⟩))

theorem Vertical.hit (h : Vertical F) (ha : a ∈ F) (w : inBar a p) :
    p ∈ frontier (unionOf F) ↔ p.2 = (a.bot:ℝ) ∨ p.2 = (a.top:ℝ) := by
  rw [(h.near_bar ha w).rim,full,on_rim]
  exact ⟨fun g => (g.2.2.resolve_left (ne_of_gt w.1.1)).resolve_left (ne_of_lt w.1.2),
    fun g => ⟨⟨w.1.1.le,w.1.2.le⟩,w.2,.inr (.inr g)⟩⟩

theorem first_hit (h : Vertical F) (ha : a ∈ F) {x : ℝ}
    (lx : (a.col:ℝ) < x) (rx : x < a.col + (1:ℝ)) :
    IsLeast {y : ℝ | (a.bot:ℝ) < y ∧ (x,y) ∈ frontier (unionOf F)} (a.top:ℝ) := by
  have bt : (a.bot:ℝ) < a.top := Int.cast_lt.mpr (h.pos a ha)
  refine ⟨⟨bt,(h.hit ha (p:=(x,a.top)) ⟨⟨lx,rx⟩,bt.le,le_rfl⟩).mpr (.inr rfl)⟩,?_⟩
  rintro y ⟨byl,g⟩
  by_contra bad
  have e := (h.hit ha (p:=(x,y)) ⟨⟨lx,rx⟩,byl.le,le_of_not_ge bad⟩).mp g
  exact e.elim (ne_of_gt byl) (fun eq => bad eq.ge)

end SmallCover.Draft.Mesh.Surgery
