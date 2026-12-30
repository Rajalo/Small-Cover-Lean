import SmallCover.Draft.PieceCompletion2

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Material
set_option maxHeartbeats 2200000
open Set Grid Scheme
variable {d q : ℕ} {X A B : Set (Pt d)} {l : ℝ}

open Ray Logic Exchange Planar Reuse Lattice Reuse.Template
variable {n B M : ℕ} {E : Fin n → Edge} {P : Set Plane}

theorem cell_sign {J : Type} {f : J → Pt d →L[ℝ] ℝ} {b : J → ℝ}
    {σ : J → AffineSign} {x : Pt d} (h : x ∈ affineCell f b σ) :
    (fun i => affineSign (affineValue (f i) (b i) x)) = σ :=
  funext fun i => (AffineSign.holds_iff _ _).mp (h i)

theorem polygon (h : Boundary E P) (pr : proper E) : Poly (interior (polyXY P)) := by
  refine ⟨Fin n,inferInstance,normal ∘ E,fun i => (bias (E i):ℝ),?_⟩
  rintro σ ⟨x,hx,a⟩ y hy
  have e : signs E y = signs E x := (cell_sign hy).trans (cell_sign hx).symm
  rwa [← signs_iff h pr,e,signs_iff h pr]

theorem output_box (h : Boundary E P) (pr : proper E) (p : 0 < q) (s : Shift M)
    (j : At (Placement (M*q) q)) : Poly (readBox (polyXY P) p s j) := by
  let e := zoom (base s j.1) p
  let W := win q (window (N:=M*q) (q:=q) j.2)
  have eq : readBox (polyXY P) p s j = closure (interior (polyXY P) ∩ (e.symm '' W)) := by
    change e.symm '' closure (interior (e '' polyXY P) ∩ W) = _
    rw [e.symm.image_closure,← e.image_interior,Set.image_inter e.symm.injective]
    simp [image_image]
  rw [eq]
  exact ((polygon h pr).meet ((Poly.window _ _).pull _ p)).close

theorem token_sign {J : Type} [Fintype J] [DecidableEq J]
    (T : Template J) (p : Param) (D : Label J → Prop) (i : T.Tag p) :
    Cellwise (affineCell T.planes (T.offset p)) (T.record D i) := by
  apply cellwise_component_closure _ (affineCell_preconnected _ _)
    (affineCell_cover _ _) (affineCell_closure_cellwise _ _)
  rintro σ ⟨x,hx,m⟩ y hy
  change D (readSigns T p y)
  have e : readSigns T p y = readSigns T p x := (cell_sign hy).trans (cell_sign hx).symm
  rw [e]
  exact m

theorem output_connected (E : Fin n → Edge) (P : Set Plane) (B : ℕ) (p : 0 < q) (s : Shift M)
    (j : At (Token n (M*q) q)) : Poly (readPart p s (decodeJob E P B q s) j) := by
  apply Poly.pull
  let T := moving E (offset s) (M*q) M q (frame B M)
  let u := rawTranslationPoint (encode (frame B M) j.1)
  refine ⟨_,inferInstance,T.planes,T.offset u,?_⟩
  rintro σ ⟨x,hx,m⟩ y hy
  obtain ⟨i,k,g⟩ := mem_iUnion₂.mp m
  exact mem_iUnion₂.mpr ⟨i,k,token_sign T u _ i σ ⟨x,hx,g⟩ hy⟩

open Stars Stars.Fans Panels
theorem output_grid {J : Type} [Fintype J] {V : View J} {U : Set Space}
    (h : V.describes U) (p : 0 < q) (v : V.Job q) :
    Poly ((zoom (0:Space) p).symm '' (V.readJob q v).2) := by
  apply Poly.pull
  let T := (V.cut q v.1).tab.D
  refine ⟨_,inferInstance,T.f,T.b,?_⟩
  rintro σ ⟨x,hx,m⟩ y hy
  have e : key T x = key T y := (cell_sign hx).trans (cell_sign hy).symm
  exact ((h.cut q v.1).closed v.2).signs x y e |>.mp m

end SmallCover.Draft.Material
