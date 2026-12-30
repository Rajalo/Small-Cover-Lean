import SmallCover.Draft.Stars
/-! Section 4. A contact graph using meetings of atom closures *inside*
the open material S. This variant does not need path perturbations. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Glue
variable {X I : Type*} [TopologicalSpace X] [Fintype I]
def Adj (S : Set X) (A : I → Set X) (i j : I) : Prop :=
  ∃ w ∈ S, w ∈ closure (A i) ∧ w ∈ closure (A j)

/-- Lower-dimensional contacts are safe only when the contact belongs
to the open window material. The cells themselves need not be closed. -/
theorem components (S : Set X) (A : I → Set X)
    (sub : ∀ i, A i ⊆ S) (conn : ∀ i, IsPreconnected (A i))
    (dense : S ⊆ closure (⋃ i, A i)) {i j : I} {x y : X}
    (hx : x ∈ S ∩ closure (A i)) (hy : y ∈ S ∩ closure (A j)) :
    y ∈ connectedComponentIn S x ↔ Relation.ReflTransGen (Adj S A) i j := by
  let F (a : I) := S ∩ closure (A a)
  let K := connectedComponentIn S x
  have ks : K ⊆ S := connectedComponentIn_subset S x
  have within (k : I) : IsPreconnected (F k) :=
    (conn k).subset_closure (fun _ h => ⟨sub k h,subset_closure h⟩) Set.inter_subset_right
  constructor
  · intro hit
    let L (w : X) := ∃ a, Relation.ReflTransGen (Adj S A) i a ∧ w ∈ F a
    have step (u v : X) (k : I) (hu : u ∈ F k) (hv : v ∈ F k) (h : L u) : L v := by
      obtain ⟨a,ha,hua⟩ := h
      exact ⟨k,ha.tail ⟨u,hu.1,hua.2,hu.2⟩,hv⟩
    have cover : K ⊆ ⋃ a, closure (A a) := by
      rw [← closure_iUnion_of_finite]
      exact ks.trans dense
    have eq : L x = L y := Stars.propagate isPreconnected_connectedComponentIn
      (fun a => closure (A a)) (fun _ => isClosed_closure) cover (fun a w => w ∈ F a)
      (fun _ _ w hw ha hb _ => ⟨w,⟨ks hw,ha⟩,⟨ks hw,hb⟩⟩) L
      (fun k u v hu hv => propext ⟨step u v k hu hv,step v u k hv hu⟩)
      (i:=i) (j:=j) ⟨x,mem_connectedComponentIn hx.1,hx.2⟩ ⟨y,hit,hy.2⟩ hx hy
    obtain ⟨a,ha,hya⟩ := eq.mp (show L x from ⟨i,.refl,hx⟩)
    exact ha.tail ⟨y,hy.1,hya.2,hy.2⟩
  · intro reach
    suffices h : F j ⊆ K from h hy
    clear hy
    induction reach with
    | refl => exact (within i).subset_connectedComponentIn hx Set.inter_subset_left
    | @tail a b _ step ih =>
      obtain ⟨w,hw,ha,hb⟩ := step
      have hkw := ih ⟨hw,ha⟩
      unfold K
      rw [connectedComponentIn_eq hkw]
      exact (within b).subset_connectedComponentIn ⟨hw,hb⟩ Set.inter_subset_left
end SmallCover.Draft.Glue
