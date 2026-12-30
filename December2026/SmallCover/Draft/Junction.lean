import SmallCover.Draft.Door

/-! Both orientations of a horizontal bridge, including its two
exposed edges. The connectedness proof is local to the new attachment. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Bars
open Set Filter Topology
set_option maxHeartbeats 1800000


variable {P A B H : Set Plane} {l r b t l' r' b' t' u v c d w z : ℝ}

def Junction (A B H : Set Plane) :=
  ∃ w z c d, Door A H w c d ∧ Door B H z c d ∧
    frontier H \ (interior A ∪ interior B) =
    horiz (min w z) (max w z) c ∪ horiz (min w z) (max w z) d

theorem Junction.flip (h : Junction A B H) : Junction B A H := by
  obtain ⟨p,q,x,y,a,e,g⟩ := h
  exact ⟨q,p,x,y,e,a,by rw [union_comm (interior B),g,min_comm,max_comm]⟩

theorem bridge_shape
    (x₁ : l < u) (x₂ : u < r) (x₃ : r < l') (x₄ : l' < v) (x₅ : v < r')
    (y₁ : b < c) (y₂ : d < t) (y₃ : b' < c) (y₄ : d < t') (cd : c < d) :
    Junction (plate l r b t) (plate l' r' b' t') (plate u v c d) := by
  refine ⟨r,l',c,d,
    cut_side (z:=l) (x₁.trans x₂) (.inr ⟨rfl,rfl⟩) x₂ (x₃.trans x₄) (.inl x₁) y₁ y₂ cd,
    cut_side (z:=r') (x₄.trans x₅) (.inl ⟨rfl,rfl⟩) (x₂.trans x₃) x₄ (.inr x₅) y₃ y₄ cd,?_⟩
  rw [min_eq_left x₃.le,max_eq_right x₃.le]
  ext p
  simp only [mem_diff,on_rim,mem_union,plate_open,horiz,mem_prod,mem_Icc,mem_singleton_iff]
  constructor
  · rintro ⟨⟨a,g,e⟩,f⟩
    have j : r ≤ p.1 := le_of_not_gt fun h => f
      (.inl ⟨⟨by linarith,h⟩,by linarith,by linarith⟩)
    have k : p.1 ≤ l' := le_of_not_gt fun h => f
      (.inr ⟨⟨h,by linarith⟩,by linarith,by linarith⟩)
    rcases e with s|s|s|s
    · exfalso; linarith
    · exfalso; linarith
    · exact .inl ⟨⟨j,k⟩,s⟩
    · exact .inr ⟨⟨j,k⟩,s⟩
  · rintro (⟨a,h⟩|⟨a,h⟩)
    · exact ⟨⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,.inr (.inr (.inl h))⟩,
        fun j => by rcases j with j|j <;> linarith⟩
    · exact ⟨⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,.inr (.inr (.inr h))⟩,
        fun j => by rcases j with j|j <;> linarith⟩

theorem Junction.detour (h : Junction A B H)
    (loc : ∀ x ∈ H, x ∈ interior P ↔ x ∈ interior A) (cl : IsClosed H) :
    IsConnected ((frontier B \ interior H) ∪ (frontier H \ (interior P ∪ interior B))) := by
  obtain ⟨w,z,c,d,_,b,e⟩ := h
  have eq : frontier H \ (interior P ∪ interior B) = frontier H \ (interior A ∪ interior B) := by
    ext x
    simp only [mem_diff,mem_union]
    exact and_congr_right fun hx =>
      not_congr (or_congr (loc x (cl.closure_eq ▸ hx.1)) Iff.rfl)
  rw [eq,e,← union_assoc]
  have pos := (min_le_right w z).trans (le_max_right w z)
  have hit : z ∈ Icc (min w z) (max w z) := ⟨min_le_right ..,le_max_right ..⟩
  exact IsConnected.union ⟨(z,d),.inl b.upper,hit,rfl⟩
    (IsConnected.union ⟨(z,c),b.lower,hit,rfl⟩ b.remainder (horiz_conn pos c))
    (horiz_conn pos d)

theorem grow_branch (h : Junction A B H) (p : IsClosed P) (q : IsClosed B) (cl : IsClosed H)
    (ca : IsClosed A) (a : A ⊆ P) (sep : Disjoint P B)
    (loc : ∀ x ∈ H, x ∈ interior P ↔ x ∈ interior A)
    (seam : interior (P ∪ B ∪ H) = interior P ∪ interior B ∪ interior H)
    (old : regularJob P ∧ IsConnected (frontier P)) (rb : regularJob B) (rh : regularJob H) :
    regularJob (P ∪ B ∪ H) ∧ IsConnected (frontier (P ∪ B ∪ H)) := by
  have h' := h.detour loc cl
  obtain ⟨w,z,c,d,da,db,_⟩ := h
  constructor
  · obtain ⟨u,x,y⟩ := da.overlap
    obtain ⟨v,l,r⟩ := db.overlap
    have s := Frame.weld old.1 rh u (interior_mono a x) y
    rw [union_right_comm]
    exact Frame.weld s rb v (interior_mono subset_union_right r) l
  · obtain ⟨u,f,g⟩ := da.touches
    have hit : u ∈ frontier P :=
      ⟨subset_closure (a (ca.closure_eq ▸ f.1)),fun t => f.2 ((loc u g).mp t)⟩
    exact bridge_frontier p q cl sep seam old.2 ⟨u,hit,g⟩ h'

end SmallCover.Draft.Mesh.Bars
