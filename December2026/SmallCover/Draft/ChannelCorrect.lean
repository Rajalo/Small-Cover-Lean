import SmallCover.Draft.ChannelProgram

/-! End-to-end statement for the marked-input algorithm, including
output size and all budgets. Counts refer to rectangle records. No
bound here depends on how many lattice columns the input spans. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Surgery
open Set Filter Topology
set_option maxHeartbeats 2800000

open Bars

open Cycles
variable {n : ℕ} {L : List Rect} {a b : Fin n → ℤ} {d : Drawing}

theorem scan_length (L : List Rect) (A : List ℤ) :
    (A.flatMap (probe L)).length ≤ A.length*L.length := by
  induction A with
  | nil => simp
  | cons i A ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (probe_size L i)

theorem emitted_mouths (L : List Rect) (a b : Fin n → ℤ) :
    (mouths L a b).length = 2*n := by
  have size (A : List (Fin n)) :
      (A.flatMap fun i => eachSide i (a i) (b i) (hitHeight L (a i) (b i))).length =
        2*A.length := by
    induction A with
    | nil => simp
    | cons i A ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      simp only [eachSide,List.length_cons,List.length_nil]
      omega
  rw [mouths,size,List.length_finRange]

theorem opening_size (d : Drawing) (a b : Fin n → ℤ) :
    (openHoles d a b).faces.length ≤ (2*n+1)*d.faces.length + 2*n := by
  have l : (keepBars d.faces a b).length ≤ n*d.faces.length := by
    apply (List.length_filter_le ..).trans
    simpa only [List.length_ofFn] using scan_length d.faces (List.ofFn a)
  have r := compressed_size d.faces (List.ofFn a)
  rw [List.length_ofFn] at r
  rw [openHoles]
  dsimp only
  rw [cutFaces,List.length_append,List.length_map,emitted_mouths,fixedFaces,
    List.length_append,List.length_map]
  apply Nat.add_le_add_right
  exact (Nat.add_le_add r l).trans (by apply le_of_eq; ring)

theorem Ready.region {D : Cycles n} (h : Ready d.faces a b D) (w : 0 < d.denominator) :
    (openHoles d a b).region = unitImage d.denominator D.Q := by
  change unitImage (factor n * d.denominator) (material (entries (cutFaces d.faces a b))) = _
  rw [← h.drawn]
  ext p
  rw [to_mesh (mul_pos (factor_pos n) w),to_mesh w,to_mesh (factor_pos n)]
  simp only [Int.cast_mul,mul_assoc]

theorem hit_correct (M : Marked L a b) (i : Fin n)
    {x : ℝ} (hx : x ∈ Icc ((a i:ℝ)+lo i) ((a i:ℝ)+hi i)) :
    IsLeast {y | (b i:ℝ) < y ∧ (x,y) ∈ frontier (material (entries L))}
      (hitHeight L (a i) (b i):ℝ) := by
  obtain ⟨D,h⟩ := M.ready
  have g := D.first i (x:=x) (by rw [Cycles.l,Cycles.r,h.col]; exact hx)
  rw [Cycles.t,Cycles.b,h.base,h.mat] at g
  rwa [h.scanned]

theorem open_correct (M : Marked d.faces a b) (w : 0 < d.denominator) :
    let q := openHoles d a b
    q.budget = d.budget ∧ q.denominator = 16*((n:ℤ)+1)*d.denominator ∧
    0 < q.denominator ∧ q.faces.length ≤ (2*n+1)*d.faces.length + 2*n ∧
    simple q.region ∧ q.region ⊆ d.region ∧
    (turns q.region \ turns d.region).Finite ∧ (turns q.region \ turns d.region).ncard ≤ 4*n ∧
    (∀ (j : ℤ) (s y : ℝ), 1/(d.denominator:ℝ)/2 < s → s < 1/(d.denominator:ℝ) →
      (((j:ℝ)/d.denominator+s,y) ∈ q.region ↔ ((j:ℝ)/d.denominator+s,y) ∈ d.region)) ∧
    ∀ K, (HasBoxes 1 q.region K ↔ HasBoxes 1 d.region K) ∧
      (discoCover 1 q.region K ↔ discoCover 1 d.region K) ∧
      (discoPartition 1 q.region K ↔ discoPartition 1 d.region K) := by
  obtain ⟨D,h⟩ := M.ready
  refine ⟨rfl,rfl,mul_pos (factor_pos n) w,opening_size d a b,?_⟩
  have e : d.region = unitImage d.denominator D.P := by rw [h.mat]; rfl
  rw [h.region w,e]
  obtain ⟨s,u,_,f,g,m⟩ := D.opening w
  exact ⟨s,u,f,g,m,D.exact_budget w⟩

end SmallCover.Draft.Mesh.Surgery
