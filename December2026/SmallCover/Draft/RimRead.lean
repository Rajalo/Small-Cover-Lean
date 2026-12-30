import SmallCover.Draft.RimOutput

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Rim
set_option maxHeartbeats 2200000

open Set Bars Filter Topology
variable {F : List Rect} {i j : ℤ} {p : Plane}

variable {C : ℤ} (A : Grid F C) (x y : Point F C)

/-! Reading the interior from the oriented boundary alone.
Scan right in the open row. The first vertical boundary must point up.
Taking closed cells at the end restores every boundary point. -/

def listed (b : Outline) (u v : Addr) := ∃ L ∈ b.loops, (u,v) ∈ L

def insideCell (b : Outline) (i j : ℤ) :=
  ∃ a > i, listed b (a,j) (a,j+1) ∧
    ∀ t, i < t → t < a → ¬ listed b (t,j+1) (t,j)

def decode (b : Outline) := unitImage b.scale
  {p : Plane | ∃ i j, insideCell b i j ∧ p.1 ∈ band i ∧ p.2 ∈ band j}

variable {d : Drawing} (G : Grid d.faces C)

theorem reported {u v : Addr} : listed (pack d G) u v ↔ arc (filled d.faces) u v := by
  rw [listed,pack]
  dsimp only
  rw [trace_iff]
  constructor
  · rintro ⟨t,h⟩
    change (t.val,(cycles G t).val) = (u,v) at h
    rcases Prod.mk.inj h with ⟨rfl,rfl⟩
    exact go G t
  intro h
  let t : Point d.faces C := ⟨u,(vertex G).mpr (source h)⟩
  exact ⟨t,Prod.ext rfl (unique (no_branch G.sep) (go G t) h)⟩

theorem rise : listed (pack d G) (i,j) (i,j+1) ↔
    filled d.faces (i-1) j = true ∧ filled d.faces i j = false := by
  rw [reported]
  simp [steps]
  omega

theorem fall : listed (pack d G) (i,j+1) (i,j) ↔
    filled d.faces i j = true ∧ filled d.faces (i-1) j = false := by
  rw [reported]
  simp [steps]
  omega

theorem scan : insideCell (pack d G) i j ↔ filled d.faces i j = true := by
  constructor
  · rintro ⟨a,lt,u,h⟩
    obtain ⟨g,_⟩ := (rise G).mp u
    suffices ∀ n : ℕ, ∀ r : ℤ, a-r ≤ n → i ≤ r → r < a → filled d.faces r j = true by
      exact this (a-i).toNat i (by omega) le_rfl lt
    intro n
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro r rn ri ra
      by_cases e : r = a-1
      · exact e.symm ▸ g
      have t := ih (r+1) (by omega) (by omega) (by omega)
      cases w : filled d.faces r j
      · exact (h (r+1) (by omega) (by omega) ((fall G).mpr ⟨t,by simpa using w⟩)).elim
      · rfl
  intro h
  suffices ∀ n : ℕ, ∀ r : ℤ, C-r ≤ n → i ≤ r → filled d.faces r j = true →
      (∀ t, i ≤ t → t ≤ r → filled d.faces t j = true) → insideCell (pack d G) i j by
    exact this (C-i).toNat i (by omega) le_rfl h (by intro t l r; rw [show t = i by omega,h])
  intro n
  induction n with
  | zero =>
    intro r rn _ hr _
    obtain ⟨e,he,_,a,_⟩ := filled_iff.mp hr
    have b : e.2.1 ≤ C := (G.size e he).2.1
    omega
  | succ n ih =>
    intro r rn ri hr all
    cases w : filled d.faces (r+1) j
    · refine ⟨r+1,by omega,(rise G).mpr ⟨by simpa using hr,w⟩,?_⟩
      intro t ti tr z
      have f := ((fall G).mp z).2
      rw [all (t-1) (by omega) (by omega)] at f
      contradiction
    apply ih (r+1) (by omega) (by omega) w
    intro t lo hi
    rcases hi.eq_or_lt with rfl|l
    · exact w
    exact all t lo (by omega)

theorem reconstruct : decode (pack d G) = d.region := by
  change unitImage d.denominator _ = unitImage d.denominator (region d.faces)
  apply congrArg
  ext z
  constructor
  · rintro ⟨a,b,h,x,y⟩
    exact cell_in ((scan G).mp h) ⟨x,y⟩
  intro h
  obtain ⟨a,b,x,y,g⟩ := closed_cells G.pos h
  exact ⟨a,b,(scan G).mpr g,x,y⟩

end SmallCover.Draft.Mesh.Rim
