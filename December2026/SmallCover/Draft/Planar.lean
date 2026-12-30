import SmallCover.Draft.Sweep
import SmallCover.Draft.Columns

/-! A concrete square instance for the row sweep. Local coordinates are
in mesh units. The district has N = Mq rows. The position with index c
has start c−q and side q+1. The occupied material can be an infinite set. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Planar
open Sweep
abbrev Placement (N q : ℕ) := Fin (N+q) × Fin (N+q)
def span (q i c : ℕ) := i ≤ c ∧ c ≤ i+q
def coord (q : ℕ) {n : ℕ} (c : Fin n) := (c.val:ℝ) - q
def corner {N q : ℕ} (c : Placement N q) : Plane := (coord q c.1, coord q c.2)
def cell (i j : ℕ) (p : Plane) :=
  (i:ℝ) < p.1 ∧ p.1 < (i:ℝ)+1 ∧ (j:ℝ) < p.2 ∧ p.2 < (j:ℝ)+1

theorem span_iff {x : ℝ} {i : ℕ} (h : (i:ℝ) < x) (h' : x < (i:ℝ)+1) (q c : ℕ) :
    (c:ℝ)-q ≤ x ∧ x ≤ (c:ℝ)-q+((q:ℝ)+1) ↔ span q i c := by
  constructor
  · rintro ⟨hl,hr⟩
    have a : i < c+1 := by
      have : (i:ℝ) < (c:ℝ)+1 := by linarith
      exact_mod_cast this
    have b : c < i+q+1 := by
      have : (c:ℝ) < (i:ℝ)+q+1 := by linarith
      exact_mod_cast this
    unfold span
    omega
  · rintro ⟨hl,hr⟩
    have a : (i:ℝ) ≤ c := by exact_mod_cast hl
    have b : (c:ℝ) ≤ (i:ℝ)+q := by exact_mod_cast hr
    constructor <;> linarith

def choices (N q i j : ℕ) := Finset.univ.filter fun c : Placement N q =>
  span q i c.1.val ∧ span q j c.2.val

theorem constant {N q i j : ℕ} {p : Plane} (hp : cell i j p) (c : Placement N q) :
    Sq ((q:ℝ)+1) (corner (N:=N) (q:=q) c) p ↔ c ∈ choices N q i j := by
  obtain ⟨a,b,d,e⟩ := hp
  simp only [choices, Finset.mem_filter, Finset.mem_univ, true_and, Sq,corner,coord,
    ← span_iff a b, ← span_iff d e, and_assoc]

def marked (P : Set Plane) (i j : ℕ) := ∃ p ∈ P, cell i j p
def grid (P : Set Plane) (N q : ℕ) : Instance (Placement N q) where
  first c := c.2.val-q
  last c := c.2.val
  needs j := ((Finset.range N).filter fun i => marked P i j).image fun i => choices N q i j
  valid := by
    intro j W hW c hc
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hW
    obtain ⟨a,b⟩ := (Finset.mem_filter.mp hc).2.2
    exact ⟨by omega,a⟩

def openDemand (P : Set Plane) (N : ℕ) :=
  {p ∈ P | ∃ i < N, ∃ j < N, cell i j p}

theorem cover_equivalence (P : Set Plane) (N q : ℕ) (A : Finset (Placement N q)) :
    covers (grid P N q) N A ↔
      ∀ p ∈ closure (openDemand P N), ∃ c ∈ A, Sq ((q:ℝ)+1) (corner (N:=N) (q:=q) c) p := by
  let R (c : Placement N q) := {p | Sq ((q:ℝ)+1) (corner (N:=N) (q:=q) c) p}
  constructor
  · intro ha
    have closed : IsClosed (⋃ c ∈ A, R c) := isClosed_biUnion_finset fun _ _ =>
      (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_fst continuous_const).inter
          ((isClosed_le continuous_const continuous_snd).inter
            (isClosed_le continuous_snd continuous_const)))
    have sub : openDemand P N ⊆ ⋃ c ∈ A, R c := by
      rintro p ⟨hp,i,hi,j,hj,hc⟩
      have hw : choices N q i j ∈ (grid P N q).needs j :=
        Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,p,hp,hc⟩,rfl⟩
      obtain ⟨c,ha',hx⟩ := ha j hj _ hw
      exact Set.mem_iUnion₂.mpr ⟨c,ha',(constant hc c (N:=N) (q:=q)).mpr hx⟩
    intro p hp
    simpa only [Set.mem_iUnion,exists_prop,R,Set.mem_setOf_eq] using closure_minimal sub closed hp
  · intro ha j hj W hw
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hi,p,hp,hc⟩ := Finset.mem_filter.mp hi
    obtain ⟨c,hA,h⟩ := ha p (subset_closure ⟨hp,i,Finset.mem_range.mp hi,j,hj,hc⟩)
    exact ⟨c,hA,(constant hc c (N:=N) (q:=q)).mp h⟩

theorem local_sweep (P : Set Plane) (N q K : ℕ) :
    (∃ a ∈ table (grid P N q) N, a.2 ≤ K) ↔
    ∃ A : Finset (Placement N q), (∀ p ∈ closure (openDemand P N),
      ∃ c ∈ A, Sq ((q:ℝ)+1) (corner (N:=N) (q:=q) c) p) ∧ A.card ≤ K := by
  rw [sweep]
  simp_rw [cover_equivalence]

theorem state_bound (P : Set Plane) (N q n : ℕ) :
    (table (grid P N q) n).card ≤ 2^((N+q)*(q+1)) := by
  let F := Finset.univ.filter fun c : Placement N q => c.2.val-q < n ∧ n ≤ c.2.val
  have h (c : F) : c.val.2.val-n < q+1 := by
    have := (Finset.mem_filter.mp c.property).2
    omega
  let f (c : F) : Fin (N+q) × Fin (q+1) := (c.val.1,⟨_,h c⟩)
  have inj : Function.Injective f := by
    intro a b hab
    have ha := (Finset.mem_filter.mp a.property).2
    have hb := (Finset.mem_filter.mp b.property).2
    have e : a.val.2.val-n = b.val.2.val-n := congrArg (fun t => t.2.val) hab
    exact Subtype.ext (Prod.ext (congrArg (fun t : Fin (N+q) × Fin (q+1) => t.1) hab) (Fin.ext (by omega)))
  have hc : F.card ≤ (N+q)*(q+1) := by
    simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] using
      Fintype.card_le_of_injective f inj
  exact (states (grid P N q) n).trans (Nat.pow_le_pow_right (by decide) hc)
end SmallCover.Draft.Planar
