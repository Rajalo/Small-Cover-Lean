import SmallCover.Draft.PanelJobs
import SmallCover.Draft.PanelCursor

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Panels
set_option maxHeartbeats 2200000

open Set Grid Stars Stars.Fans
set_option maxRecDepth 3000

open Scheme
variable {J : Type} [Fintype J] {U P : Set Space} {a c : Coord} {b : ℕ}

namespace View
open Finset Clip
variable (V : View J)

def cap (n : ℕ) := 4*(2*(n+6)+1)^3

def collect (L : Finset Coord) (b : ℕ) : Finset (V.Job b) :=
  (groups L b).biUnion fun a =>
    Finset.univ.image (fun g : (V.cut b a).Part => (⟨a,g⟩ : V.Job b))

theorem collect_iff (L : Finset Coord) (v : V.Job b) :
    v ∈ V.collect L b ↔ v.1 ∈ groups L b := by
  constructor
  · intro w
    obtain ⟨u,m,q⟩ := mem_biUnion.mp w
    obtain ⟨g,_,rfl⟩ := mem_image.mp q
    exact m
  exact fun w => mem_biUnion.mpr ⟨v.1,w,mem_image.mpr ⟨v.2,mem_univ _,rfl⟩⟩

theorem count (b : ℕ) (a : Coord) :
    Fintype.card (V.cut b a).Part ≤ cap (Fintype.card J) := by
  simpa [cap,Plus,Fintype.card_sum,Fintype.card_prod] using (V.cut b a).size

theorem mesh_size (v : V.Job b) :
    (V.render b v).length ≤ cap (Fintype.card J)^3 := by
  let B := V.cut b v.1
  simpa [cap,Plus,Table.list,Fintype.card_sum,Fintype.card_prod] using
    output_count B.row Table.list B.fallback (B.wall v.2)

theorem complete_sub (L : Finset Coord) (b : ℕ) : groups L b ⊆ L := by
  intro a m
  exact (group_iff L).mp m (inside_iff.mpr fun j => by omega)

theorem collect_bound (L : Finset Coord) (b : ℕ) :
    (V.collect L b).card ≤ L.card*cap (Fintype.card J) := by
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun a _ => card_image_le.trans
    (card_univ.trans_le (V.count b a)))).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_le_card (complete_sub L b))

/-- Test the cross products for precisely the voxels in each
retained window. The same tests generate both incidence lists. -/
def tests (L : Finset Coord) (b : ℕ) :=
  ∑ a ∈ groups L b, ∑ k ∈ locations b a,
    Fintype.card (V.cut b a).Part * Fintype.card (V.voxel k).Part

theorem tests_bound (L : Finset Coord) (b : ℕ) :
    V.tests L b ≤ L.card*((b+1)^3 * cap (Fintype.card J)^2) := by
  have inner (a : Coord) :
      (∑ k ∈ locations b a, Fintype.card (V.cut b a).Part * Fintype.card (V.voxel k).Part)
        ≤ (b+1)^3 * cap (Fintype.card J)^2 := by
    apply (sum_le_sum fun k _ => Nat.mul_le_mul (V.count b a) (V.count 0 k)).trans
    rw [sum_const,smul_eq_mul,locations_count,sq]
  apply (sum_le_sum (fun a _ => inner a)).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_le_card (complete_sub L b))

variable {V}

theorem describes.batch (h : V.describes (interior P)) (L : Finset Coord) (b : ℕ) (j : Key3) :
    (∃ v ∈ V.collect L b, V.readJob b v = j) ↔
      closedWindow b j.1 ⊆ ⋃ k ∈ L, closedWindow 0 k ∧
        ∃ y ∈ interior P ∩ win b j.1, j.2 = region P b j.1 y := by
  rw [← window_covered]
  constructor
  · rintro ⟨v,m,rfl⟩
    exact ⟨(V.collect_iff L v).mp m,h.sound v⟩
  rintro ⟨m,g⟩
  obtain ⟨v,rfl,_⟩ := h.names j g
  exact ⟨v,(V.collect_iff L v).mpr m,rfl⟩

attribute [local irreducible] Grid.zone

theorem describes.local_rows (h : V.describes (interior P)) (p : 0 < b)
    (u : Block) (i : V.Vertex) (e : owner b i.1 ∈ zone u 8) :
    h.atoms.jobRow b i = ((V.collect (neighborhood b u) b).filter (V.related b i)).image
      (V.readJob b) := by
  ext j
  constructor
  · intro m
    obtain ⟨x,y,g,_⟩ := (h.atoms.job_mem _ _).mp m
    obtain ⟨v,rfl,_⟩ := h.names j (b:=b) ⟨x,y,g⟩
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨(V.collect_iff _ _).mpr
      (window_near u p e (h.atoms.site m).1),(h.incidence i v).mpr m⟩,rfl⟩
  intro m
  obtain ⟨v,r,rfl⟩ := mem_image.mp m
  exact (h.incidence i v).mp (mem_filter.mp r).2

end View
end SmallCover.Draft.Panels
