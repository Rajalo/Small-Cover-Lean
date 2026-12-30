import SmallCover.Draft.DiscoReduction

/-! The connectivity example following Corollary 30. Coordinates are
multiplied by 160. The hole is (64,256) × (48,112), and the channel
occupies the closed strip [67,69] above it. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh
open Set
set_option maxHeartbeats 1000000

namespace Frame


def bar (l r b t : ℤ) := box ((l,b),(r,t))
def postL := bar 0 64 0 160
def postR := bar 256 320 0 160
def floorStrip := bar 0 320 0 48
def roof (l r : ℤ) := bar l r 112 160

def base := (floorStrip ∪ postL) ∪ postR
def before := base ∪ roof 0 320
def trench := roof 67 69
def after := (base ∪ roof 0 67) ∪ roof 69 320
def wing (w : ℤ) := (bar 0 160 0 48 ∪ postL) ∪ roof 0 w
def east := (bar 160 320 0 48 ∪ postR) ∪ roof 160 320
def loose := roof 69 160

theorem bar_regular {l r b t : ℤ} (x : l < r) (y : b < t) : regularJob (bar l r b t) := by
  have a := Int.cast_lt (R:=ℝ) |>.mpr x
  have d := Int.cast_lt (R:=ℝ) |>.mpr y
  simp only [regularJob,bar,box,interior_prod_eq,interior_Icc]
  exact ⟨(isConnected_Ioo a).prod (isConnected_Ioo d), rectangle_closure a d⟩

theorem weld {S T : Set Plane} (hs : regularJob S) (ht : regularJob T) (z : Plane)
    (x : z ∈ interior S) (y : z ∈ interior T) : regularJob (S ∪ T) := by
  have h := IsConnected.union ⟨z,x,y⟩ hs.1 ht.1
  have eq : closure (interior S ∪ interior T) = S ∪ T := by rw [closure_union,hs.2,ht.2]
  have sub : interior S ∪ interior T ⊆ interior (S ∪ T) :=
    union_subset (interior_mono subset_union_left) (interior_mono subset_union_right)
  have cl : IsClosed (S ∪ T) := eq ▸ isClosed_closure
  exact ⟨h.subset_closure sub (interior_subset.trans eq.symm.subset),
    Subset.antisymm (closure_minimal interior_subset cl) (eq.symm.subset.trans (closure_mono sub))⟩

theorem base_regular : regularJob base := by
  have s : regularJob (floorStrip ∪ postL) :=
    weld (bar_regular (by decide) (by decide)) (bar_regular (by decide) (by decide)) (1,1)
      (by simp only [floorStrip,bar,box,interior_prod_eq,interior_Icc,mem_prod,mem_Ioo]; norm_num) (by simp only [postL,bar,box,interior_prod_eq,interior_Icc,mem_prod,mem_Ioo]; norm_num)
  apply weld s (bar_regular (by decide) (by decide)) (300,1)
  · apply interior_mono (show floorStrip ⊆ _ from subset_union_left)
    simp only [floorStrip,bar,box,interior_prod_eq,interior_Icc,mem_prod,mem_Ioo]; norm_num
  · simp only [postR,bar,box,interior_prod_eq,interior_Icc,mem_prod,mem_Ioo]; norm_num

theorem before_regular : regularJob before := by
  apply weld base_regular (bar_regular (by decide) (by decide)) (1,140)
  · apply interior_mono (show postL ⊆ base from subset_union_right.trans subset_union_left)
    simp only [postL,bar,box,interior_prod_eq,interior_Icc,mem_prod,mem_Ioo]; norm_num
  · simp only [roof,bar,box,interior_prod_eq,interior_Icc,mem_prod,mem_Ioo]; norm_num

theorem after_regular : regularJob after := by
  have s : regularJob (base ∪ roof 0 67) := by
    apply weld base_regular (bar_regular (by decide) (by decide)) (1,140)
    · apply interior_mono (show postL ⊆ base from subset_union_right.trans subset_union_left)
      simp only [postL,bar,box,interior_prod_eq,interior_Icc,mem_prod,mem_Ioo]; norm_num
    · simp only [roof,bar,box,interior_prod_eq,interior_Icc,mem_prod,mem_Ioo]; norm_num
  apply weld s (bar_regular (by decide) (by decide)) (300,140)
  · apply interior_mono (show postR ⊆ base ∪ roof 0 67 from subset_union_right.trans subset_union_left)
    simp only [postR,bar,box,interior_prod_eq,interior_Icc,mem_prod,mem_Ioo]; norm_num
  · simp only [roof,bar,box,interior_prod_eq,interior_Icc,mem_prod,mem_Ioo]; norm_num

theorem wing_regular {w : ℤ} (h : 64 ≤ w) : regularJob (wing w) := by
  have s : regularJob (bar 0 160 0 48 ∪ postL) := by
    apply weld (bar_regular (by decide) (by decide)) (bar_regular (by decide) (by decide)) (1,1)
    · simp only [bar,box,interior_prod_eq,interior_Icc,mem_prod,mem_Ioo]; norm_num
    · simp only [postL,bar,box,interior_prod_eq,interior_Icc,mem_prod,mem_Ioo]; norm_num
  apply weld s (bar_regular (by omega) (by decide)) (1,140)
  · apply interior_mono (show postL ⊆ _ from subset_union_right)
    simp only [postL,bar,box,interior_prod_eq,interior_Icc,mem_prod,mem_Ioo]; norm_num
  · simp only [roof,bar,box,interior_prod_eq,interior_Icc,mem_prod,mem_Ioo]; norm_num
    exact_mod_cast (show 1 < w by omega)

theorem east_regular : regularJob east := by
  have s : regularJob (bar 160 320 0 48 ∪ postR) := by
    apply weld (bar_regular (by decide) (by decide)) (bar_regular (by decide) (by decide)) (300,1)
    · simp only [bar,box,interior_prod_eq,interior_Icc,mem_prod,mem_Ioo]; norm_num
    · simp only [postR,bar,box,interior_prod_eq,interior_Icc,mem_prod,mem_Ioo]; norm_num
  apply weld s (bar_regular (by decide) (by decide)) (300,140)
  · apply interior_mono (show postR ⊆ _ from subset_union_right)
    simp only [postR,bar,box,interior_prod_eq,interior_Icc,mem_prod,mem_Ioo]; norm_num
  · simp only [roof,bar,box,interior_prod_eq,interior_Icc,mem_prod,mem_Ioo]; norm_num

end Frame
end SmallCover.Draft.Mesh
