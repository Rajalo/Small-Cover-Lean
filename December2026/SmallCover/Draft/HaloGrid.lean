import SmallCover.Draft.WindowCosts

/-! The 19 by 19 by 19 block neighborhood contains every full window needed by the local scan. Both the copied records and sorted forward and inverse lists are charged. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

attribute [local irreducible] Grid.zone
open Grid Finset Stars
variable {b : ℕ} {C : Cutter} {D : Surface} (h : C.ok D) (u : Block)
def bottom (b : ℕ) (v : Block) : Coord := fun i => v i * b
def neighborhood (b : ℕ) (u : Block) :=
  (zone u 9).biUnion fun v => locations (b-1) (bottom b v)

theorem neighborhood_size (p : 0 < b) : (neighborhood b u).card ≤ 19^3*b^3 := by
  apply card_biUnion_le.trans
  simp only [locations_count,Nat.sub_add_cancel p,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (zone_size u 9)

theorem neighborhood_has (p : 0 < b) (v : Coord) (m : owner b v ∈ zone u 9) :
    v ∈ neighborhood b u := by
  refine mem_biUnion.mpr ⟨owner b v,m,inside_iff.mpr (fun j => ?_)⟩
  have e := owner_range (m:=(b:ℤ)) (by exact_mod_cast p) (v j)
  simp only [bottom,owner]
  rw [add_mul,one_mul] at e
  omega

theorem window_near (p : 0 < b) {k w : Coord}
    (a : owner b k ∈ zone u 8) (g : insideGrid b w k) :
    w ∈ groups (neighborhood b u) b := by
  apply (group_iff _).mpr
  intro v hv
  have t : within (owner b k) (owner b v) 1 := by
    intro i
    have m : (0:ℤ) < b := by exact_mod_cast p
    have e := owner_range m (k i)
    have f := owner_range m (v i)
    apply neighbor m e.1 e.2 f.1 f.2
    have := g i
    have := inside_iff.mp hv i
    rw [abs_le]; omega
  exact neighborhood_has u p _ ((zone_exact _ _ _).mpr (one_more ((zone_exact _ _ _).mp a) t))

variable {P : Set Space} {I : Type} [Fintype I] {k : I → Coord} {A : I → Set Space}
  [DecidableEq I] (G : Atoms (interior P) k A)

theorem query_tables (p : 0 < b) :
    let R := G.layout p
    let W := activeBlocks b k ∩ zone u 8
    G.solution p ∩ R.policy.incident u = R.policy.run W 8 ∩ R.policy.incident u ∧
    (∀ v ∈ W, ∀ j ∈ R.policy.incident v, j.1 ∈ groups (neighborhood b u) b) ∧
    ∑ i ∈ univ.filter (fun i => owner b (k i) ∈ W), (G.jobRow b i).card ≤
      (copies b k (univ.filter fun i => k i ∈ neighborhood b u)).card := by
  intro R W
  refine ⟨G.query_solution p u,?_,?_⟩
  · intro v hv j hj
    obtain ⟨i,e,g⟩ := G.block_jobs.mp hj
    exact window_near u p (e.symm ▸ (mem_inter.mp hv).2) (G.site g).1
  have sub : (univ.filter fun i => owner b (k i) ∈ W) ⊆
      (univ.filter fun i => k i ∈ neighborhood b u) := by
    intro i m
    have a := (mem_inter.mp (mem_filter.mp m).2).2
    exact mem_filter.mpr ⟨mem_univ _,neighborhood_has u p _ ((zone_exact _ _ _).mpr
      (fun j => ((zone_exact _ _ _).mp a j).trans (by decide)))⟩
  let U := univ.filter fun i => owner b (k i) ∈ W
  let Y := U ×ˢ (univ : Finset (Digits 3 b))
  have z : Y.card ≤ (copies b k (univ.filter fun i => k i ∈ neighborhood b u)).card := by
    apply card_le_card_of_injOn (fun z => (sendTo b (k z.1) z.2,z.1))
    · intro y m
      have g := (mem_product.mp m).1
      exact mem_biUnion.mpr ⟨_,sub g,mem_image_of_mem _
        (mem_image_of_mem _ (mem_univ y.2))⟩
    rintro ⟨i,x⟩ _ ⟨j,y⟩ _ e
    have g : i = j := congrArg Prod.snd e
    subst j
    have l : sendTo b (k i) x = sendTo b (k i) y := congrArg Prod.fst e
    have m : x = y := by
      funext d
      have v := congrFun l d
      simp [sendTo] at v
      exact Fin.ext (by omega)
    rw [m]
  simpa [Y,U,Digits,Fintype.card_fun,G.row_degree] using z

include h in
theorem neighborhood_cost (p : 0 < b) :
    batchCost C D (neighborhood b u) b ≤ haloFactor C*b^6*D.n*lg (b*D.n) :=
  assemble_halo h _ p (neighborhood_size u p)

end SmallCover.Draft.Clip
