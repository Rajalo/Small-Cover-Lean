import SmallCover.Draft.LabeledRows

/-! Actual block membership, including negative cell indices, and the resulting table for the eight-color run. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Grid
set_option maxHeartbeats 2200000

open Finset
variable {I : Type} [Fintype I] {P : Set (Pt 3)} {b : ℕ} {k : I → Index 3}
  {A : I → Set (Pt 3)} (H : Atoms (interior P) k A)

def owner (b : ℕ) (i : Index 3) : Block := fun j => i j / (b:ℤ)
def activeBlocks (b : ℕ) (k : I → Index 3) := univ.image (fun i => owner b (k i))

theorem owner_range {m : ℤ} (hm : 0 < m) (i : ℤ) :
    i/m*m ≤ i ∧ i < (i/m+1)*m := by
  refine ⟨Int.ediv_mul_le _ hm.ne',?_⟩
  have h := Int.emod_add_ediv i m
  have g := Int.emod_lt_of_pos i hm
  rw [add_mul,one_mul,mul_comm (i/m)]
  omega

def Atoms.blockRows (b : ℕ) (u : Block) : List (Finset Key3) :=
  ((univ.filter fun i => owner b (k i) = u).toList).map (H.jobRow b)

theorem Atoms.block_mem {u : Block} {R : Finset Key3} :
    R ∈ H.blockRows b u ↔ ∃ i, owner b (k i) = u ∧ H.jobRow b i = R := by
  simp [Atoms.blockRows]

theorem Atoms.block_jobs {u : Block} {j : Key3} :
    j ∈ rowJobs (H.blockRows b u) ↔ ∃ i, owner b (k i) = u ∧ j ∈ H.jobRow b i := by
  rw [row_jobs]
  constructor
  · rintro ⟨R,r,g⟩
    obtain ⟨i,h,rfl⟩ := H.block_mem.mp r
    exact ⟨i,h,g⟩
  rintro ⟨i,h,g⟩
  exact ⟨_,H.block_mem.mpr ⟨i,h,rfl⟩,g⟩

def Atoms.layout (hb : 0 < b) : BlockTable Key3 where
  rows := H.blockRows b
  near := by
    intro u v j hu hv
    obtain ⟨i,rfl,a⟩ := H.block_jobs.mp hu
    obtain ⟨l,rfl,c⟩ := H.block_jobs.mp hv
    have p : (0:ℤ) < b := by exact_mod_cast hb
    intro d
    have e := owner_range p (k i d)
    have f := owner_range p (k l d)
    apply neighbor p e.1 e.2 f.1 f.2
    have m := (H.site a).1 d
    have n := (H.site c).1 d
    rw [abs_le]
    omega

def Atoms.solution (hb : 0 < b) := (H.layout hb).policy.run (activeBlocks b k) 8

theorem Atoms.eight_colors (hb : 0 < b) {O : Finset (Set (Pt 3))}
    (old : ∀ B ∈ O, Good P b B) (cov : P ⊆ covered O) :
    (H.solution hb).card ≤ (b+1)^3 * O.card ∧
    (∀ i, ∃ j ∈ H.solution hb, j ∈ H.jobRow b i) ∧
    ∀ j ∈ H.solution hb, ∃ i, j ∈ H.jobRow b i := by
  obtain ⟨T,ct,hit⟩ := H.benchmark_keys old cov
  have h (u) (_ : u ∈ activeBlocks b k) : benchmark ((H.layout hb).rows u) T ((b+1)^3) := by
    intro R r
    obtain ⟨i,_,rfl⟩ := H.block_mem.mp r
    exact ⟨(H.row_degree b i).le,hit i⟩
  obtain ⟨cost,ok,g⟩ := (H.layout hb).run_ok _ h 8
  refine ⟨(show (H.solution hb).card ≤ (b+1)^3 * (T ∩ H.solution hb).card from cost).trans (Nat.mul_le_mul_left _ ((card_le_card inter_subset_left).trans ct)),?_,?_⟩
  · intro i
    have mem : owner b (k i) ∈ activeBlocks b k := mem_image_of_mem _ (mem_univ i)
    obtain ⟨j,a,r⟩ := ok _ mem (blockColor _).isLt _ (H.block_mem.mpr ⟨i,rfl,rfl⟩)
    exact ⟨_,r,a⟩
  intro j hj
  obtain ⟨_,_,f⟩ := g _ hj
  obtain ⟨i,_,e⟩ := H.block_jobs.mp f
  exact ⟨i,e⟩

end SmallCover.Draft.Grid
