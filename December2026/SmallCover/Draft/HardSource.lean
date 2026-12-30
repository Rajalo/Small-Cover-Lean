import SmallCover.Draft.HardSize

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Hardness
set_option maxHeartbeats 2200000

open Set Bars Gadgets
variable {P Q : Set Plane} {k m : ℕ}

/-! The reduction is total on ordinary edge lists. There is no
promise on the requested clique size, and a large binary parameter
does not trigger a large mesh allocation. -/

structure Source where
  order : ℕ
  edges : List (Fin order × Fin order)
  want : ℕ

def Source.hit (G : Source) := finiteClique G.edges.toFinset G.want
def Source.size (G : Source) := G.order + G.edges.length + 2

structure Ready extends Source where
  lower : 2 ≤ want
  upper : want ≤ order

def good : Ready := ⟨⟨2,[(0,1)],2⟩,le_rfl,le_rfl⟩
def bad : Ready := ⟨⟨2,[],2⟩,le_rfl,le_rfl⟩

theorem good_yes : good.hit := by
  refine ⟨Finset.univ,by simp [good],?_⟩
  change ∀ u ∈ (Finset.univ : Finset (Fin 2)), ∀ v ∈ Finset.univ, u ≠ v →
    adjacent [(0,1)].toFinset u v
  unfold adjacent
  decide

theorem bad_no : ¬ bad.hit := by
  change ¬ finiteClique (m:=2) ∅ 2
  rintro ⟨S,h,g⟩
  have a : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using h)
  subst S
  have t := g 0 (Finset.mem_univ _) 1 (Finset.mem_univ _) (by decide)
  simp [adjacent] at t

def prepare (G : Source) : Ready :=
  if l : 2 ≤ G.want then
    if h : G.want ≤ G.order then ⟨G,l,h⟩ else bad
  else if G.want = 0 ∨ 0 < G.order then good else bad

theorem possible (G : Source) (h : G.hit) : G.want ≤ G.order := by
  obtain ⟨s,e,_⟩ := h
  exact e.symm.trans_le ((Finset.card_le_univ s).trans_eq (Fintype.card_fin _))

theorem prepare_correct (G : Source) : (prepare G).hit ↔ G.hit := by
  unfold prepare
  split
  · split
    · rfl
    · rename_i h
      exact iff_of_false bad_no (fun g => h (possible G g))
  rename_i h
  split
  · rename_i e
    apply iff_of_true good_yes
    by_cases a : G.want = 0
    · exact ⟨∅,a.symm,by simp⟩
    · have ha : 0 < G.order := e.resolve_left a
      refine ⟨{⟨0,ha⟩},by rw [Finset.card_singleton]; omega,?_⟩
      intro u hu v hv ne
      exact (ne ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm)).elim
  rename_i e
  exact iff_of_false bad_no (fun g => by have := possible G g; omega)

theorem prepare_limits (G : Source) :
    (prepare G).order ≤ G.size ∧ (prepare G).edges.length ≤ G.size ∧
      (prepare G).want ≤ G.want+2 := by
  generalize h : prepare G = r
  unfold prepare at h
  unfold Source.size
  split_ifs at h <;> subst r <;> simp only [good,bad,List.length_cons,List.length_nil] <;> omega

def limit (k : ℕ) := (120*(k+2)+41)^2
def target (s : Mode) (G : Source) :=
  let H := prepare G
  (instanceOf s H.edges H.lower, countBlocks H.want)

theorem transfer (s : Mode) (t : Task) (p : needsPrior s t) (G : Source) :
    let z := target s G
    validInput s z.1 ∧ 0 < z.2 ∧ z.2 ≤ limit G.want ∧
    (yes s t (Rim.decode z.1) z.2 ↔ G.hit) := by
  obtain ⟨a,_,b,c,w⟩ := reduction s t (prepare G).edges (prepare G).lower p
  refine ⟨a,b,c.trans ?_,w.trans (prepare_correct G)⟩
  unfold limit
  gcongr
  exact (prepare_limits G).2.2

end SmallCover.Draft.Mesh.Hardness

