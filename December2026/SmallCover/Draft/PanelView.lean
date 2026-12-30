import SmallCover.Draft.PanelTable

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Panels
set_option maxHeartbeats 2200000

open Set Grid Stars Stars.Fans
set_option maxRecDepth 3000

open Scheme
variable {J : Type} [Fintype J] {U P : Set Space} {a c : Coord} {b : ℕ}

structure View (J : Type) extends Table J where
  ok : (J → AffineSign) → Bool

namespace View
variable (V : View J)
abbrev tab := V.toTable
abbrev Node := V.tab.Node
def active (i : V.Node) := V.ok (V.tab.signs i)
def describes (U : Set Space) := represents V.row V.ok U
def opened : View J where
  toTable := V.tab
  ok σ := decide (∃ i : V.Node, V.tab.signs i = σ ∧
    CellFlags.interior V.tab.leFace V.active i = true)

variable {V}
theorem describes.read (h : V.describes U) : V.tab.Reads V.active U := by
  intro i x hx
  rw [← show V.ok (key V.tab.D x) = true ↔ x ∈ U from h x,V.tab.entry.mp hx]
  rfl

theorem describes.opened (h : V.describes U) : V.opened.describes (interior U) := by
  intro x
  change decide (∃ i : V.Node, V.tab.signs i = key V.tab.D x ∧
    CellFlags.interior V.tab.leFace V.active i = true) = true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨i,e,m⟩
    exact (h.read.openPart i x (V.tab.entry.mpr e.symm)).mp m
  intro q
  obtain ⟨i,g⟩ := V.tab.pick x
  exact ⟨i,(V.tab.entry.mp g).symm,(h.read.openPart _ _ g).mpr q⟩

open Events Ray
variable {n : ℕ} [NeZero n] {M : Fin n → Grid.Triple}
def mesh (M : Fin n → Grid.Triple) (b : ℕ) : View (Fin n) where
  row i := ⟨ratA M i,(b:ℚ)*ratB M i⟩
  fallback := 0
  ok := MeshInput.inside M

theorem scale (T : Triangulated M (charts '' P)) (co : IsCompact P)
    (inc : FaceIncidence M) (p : 0 < b) :
    (mesh M b).describes (zoom 0 p '' P) := by
  intro x
  have z := MeshInput.table_exact T (co.image charts.continuous) inc
  have g : x ∈ zoom 0 p '' P ↔ charts ((zoom 0 p).symm x) ∈
      History.Solid (MeshInput.f M) (ratB M) (MeshInput.inside M) := by
    rw [z,charts.injective.mem_set_image]
    constructor
    · rintro ⟨t,u,rfl⟩;simpa
    exact fun h => ⟨_,h,(zoom 0 p).apply_symm_apply x⟩
  rw [g]
  let y := (zoom (0:Space) p).symm x
  have coord (j) : coordinate3 j (charts y) = x j / (b:ℝ) := by
    fin_cases j <;> simp [charts,vectorPoint,coordinate3,y,zoom]
  have eq : key (mesh M b).tab.D x =
      fun i => affineSign (affineValue (MeshInput.f M i) (ratB M i) (charts y)) := by
    funext i
    have e : val (mesh M b).tab.D x i =
        (b:ℝ) * affineValue (MeshInput.f M i) (ratB M i) (charts y) := by
      rw [Table.D,value]
      have bp : (b:ℝ) ≠ 0 := by positivity
      simp only [mesh,Row.atX,ratA,View.tab,affineValue,MeshInput.f,integerSpatialForms,
        ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
        Rat.cast_intCast,Rat.cast_mul,Rat.cast_natCast,coord,mul_add,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      field_simp
    have bp : (0:ℝ) < b := by exact_mod_cast p
    unfold key
    rw [e]
    have neg (t : ℝ) : (b:ℝ)*t < 0 ↔ t < 0 := 
      ⟨fun m => lt_of_not_ge fun k => (not_le_of_gt m) (mul_nonneg bp.le k),mul_neg_of_pos_of_neg bp⟩
    simp only [affineSign,neg,mul_eq_zero,bp.ne',false_or]
  change MeshInput.inside M (key (mesh M b).tab.D x) = true ↔ _
  rw [eq]; rfl

end View
end SmallCover.Draft.Panels


