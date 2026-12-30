import SmallCover.Draft.PlanarSection
import SmallCover.Draft.PanelSection

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Material
set_option maxHeartbeats 2200000
open Set Grid Scheme
variable {d q : ℕ} {X A B : Set (Pt d)} {l : ℝ}

/-- A finite union of cells of a finite arrangement of affine hyperplanes.
This allows arbitrary real coefficients and open as well as closed faces. -/
def Poly (X : Set (Pt d)) :=
  ∃ (J : Type) (_ : Fintype J) (f : J → Pt d →L[ℝ] ℝ) (b : J → ℝ),
    Cellwise (affineCell f b) X

def Piece (X : Set (Pt d)) (l : ℝ) (A : Set (Pt d)) :=
  ∃ (u : Pt d) (U : Set (Pt d)), IsOpen U ∧ IsConnected U ∧ Poly U ∧
    U ⊆ interior X ∧ A ⊆ box u l ∧ A = closure U

def Group (X : Set (Pt d)) (l : ℝ) (A : Set (Pt d)) :=
  (∃ u, A ⊆ box u l) ∧ ∃ I : Finset (Set (Pt d)), I.Nonempty ∧
    (∀ B ∈ I, Piece X l B) ∧ A = covered I

theorem Poly.interior (p : Poly A) : Poly (interior A) := by
  obtain ⟨J,i,f,b,w⟩ := p
  exact ⟨J,i,f,b,cellwise_interior _ (affineCell_cover f b)
    (affineCell_closure_cellwise f b) _ w⟩
theorem Poly.close (p : Poly A) : Poly (closure A) := by
  obtain ⟨J,i,f,b,w⟩ := p
  exact ⟨J,i,f,b,cellwise_closure _ (affineCell_cover f b)
    (affineCell_closure_cellwise f b) _ w⟩
theorem Poly.part (p : Poly A) (x) : Poly (connectedComponentIn A x) := by
  obtain ⟨J,i,f,b,w⟩ := p
  exact ⟨J,i,f,b,cellwise_component _ (affineCell_preconnected f b) _ w x⟩
theorem Poly.meet (p : Poly A) (r : Poly B) : Poly (A ∩ B) := by
  obtain ⟨J,i,f,b,w⟩ := p
  obtain ⟨K,k,g,c,t⟩ := r
  refine ⟨J ⊕ K,inferInstance,Sum.elim f g,Sum.elim b c,?_⟩
  apply Cellwise.inter
  · exact w.refine (fun σ => ⟨σ ∘ Sum.inl,fun _ h j => h (.inl j)⟩)
  · exact (t.refine (fun σ => ⟨σ ∘ Sum.inr,fun _ h j => h (.inr j)⟩))

theorem Poly.window (z : Index d) (k : ℕ) : Poly (win k z) := by
  let f (i : Fin d × Bool) : (Pt d →L[ℝ] ℝ) := ContinuousLinearMap.proj i.1
  let b (i : Fin d × Bool) := -((z i.1:ℝ) + if i.2 then k+1 else 0)
  refine ⟨_,inferInstance,f,b,?_⟩
  rintro σ ⟨x,hx,a⟩ y hy j
  have g (r : Bool) : affineSign (affineValue (f (j,r)) (b (j,r)) y) =
      affineSign (affineValue (f (j,r)) (b (j,r)) x) :=
    ((AffineSign.holds_iff _ _).mp (hy (j,r))).trans
      ((AffineSign.holds_iff _ _).mp (hx (j,r))).symm
  have pos (w : Pt d) :
      affineSign (affineValue (f (j,false)) (b (j,false)) w) = .positive ↔
        (z j:ℝ) < w j := by
    simp [← AffineSign.holds_iff,AffineSign.holds,f,b,affineValue]
  have neg (w : Pt d) :
      affineSign (affineValue (f (j,true)) (b (j,true)) w) = .negative ↔
        w j < z j+(k:ℝ)+1 := by
    simp [← AffineSign.holds_iff,AffineSign.holds,f,b,affineValue,add_assoc]
    constructor <;> intro <;> linarith
  exact ⟨(pos y).mp ((g false).trans ((pos x).mpr (a j).1)),
    (neg y).mp ((g true).trans ((neg x).mpr (a j).2))⟩

theorem Poly.pull (p : Poly A) (u : Pt d) (h : 0 < q) : Poly ((zoom u h).symm '' A) := by
  obtain ⟨J,i,f,b,w⟩ := p
  let g (j) := (q:ℝ) • f j
  let c (j) := b j - (q:ℝ)*f j u
  have eq (x : Pt d) (j : J) :
      affineValue (f j) (b j) (zoom u h x) = affineValue (g j) (c j) x := by
    rw [show zoom u h x = (q:ℝ) • (x-u) from rfl]
    simp [affineValue,g,c]
    ring
  have loc (x) : x ∈ (zoom u h).symm '' A ↔ zoom u h x ∈ A := by
    exact ⟨by rintro ⟨y,m,rfl⟩;simpa using m,
      fun m => ⟨_,m,(zoom u h).symm_apply_apply _⟩⟩
  have sub (σ) (x) (m : x ∈ affineCell g c σ) :
      zoom u h x ∈ affineCell f b σ := fun j => by rw [eq]; exact m j
  refine ⟨J,i,g,c,?_⟩
  rintro σ ⟨x,m,a⟩ y n
  exact (loc y).mpr (w _ ⟨_,sub σ x m,(loc x).mp a⟩ (sub σ y n))

end SmallCover.Draft.Material
