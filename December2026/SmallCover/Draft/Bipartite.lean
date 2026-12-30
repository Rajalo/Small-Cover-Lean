import SmallCover.Draft.SupportExchange
import SmallCover.Draft.Stars

/-! The concluding support obstruction. The geometric input for an
enlargement of each star is exactly the common-endpoint conclusion of
the star lemma. Its incident edges cannot be augmented by a new edge.
The abstract incidence example itself is unconditional. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Obstruction
open Exchange Finset Relation
set_option maxHeartbeats 1000000

variable {s : ℕ}
abbrev Job (s : ℕ) := Sum (Fin s) (Fin s)
abbrev Tip (s : ℕ) := Fin s × Fin s

def pair (e : Tip s) : Finset (Job s) := {Sum.inl e.1, Sum.inr e.2}
def incident (v : Job s) := {e : Tip s | v ∈ pair e}
def family (s : ℕ) := Set.range (pair (s:=s))

def classValue (e : Tip s) (c : Stars.Class) := if c 0 = 0 then e.1 else e.2
def enlarges (J : Job s → Set (Tip s)) :=
  (∀ v, incident v ⊆ J v) ∧
    ∀ v, ∃ c u, ∀ e ∈ J v, classValue e c = u

theorem no_gain (big : 2 ≤ s) {J : Job s → Set (Tip s)}
    (h : enlarges J) : J = incident := by
  let a : Fin s := ⟨0,by omega⟩
  let b : Fin s := ⟨1,by omega⟩
  have ne : a ≠ b := fun g => by have e := congrArg Fin.val g; simp [a,b] at e
  funext v
  apply Set.Subset.antisymm _ (h.1 v)
  intro e he
  obtain ⟨c,u,g⟩ := h.2 v
  have w := g _ he
  cases v with
  | inl i =>
    have x := g (i,a) (h.1 _ (by simp [incident,pair]))
    have y := g (i,b) (h.1 _ (by simp [incident,pair]))
    by_cases q : c 0 = 0
    · simp only [classValue,q,if_true] at w x
      simp [incident,pair,x,w]
    · simp only [classValue,if_neg q] at x y
      exact False.elim (ne (x.trans y.symm))
  | inr i =>
    have x := g (a,i) (h.1 _ (by simp [incident,pair]))
    have y := g (b,i) (h.1 _ (by simp [incident,pair]))
    by_cases q : c 0 = 0
    · simp only [classValue,q,if_true] at x y
      exact False.elim (ne (x.trans y.symm))
    · simp only [classValue,if_neg q] at w x
      simp [incident,pair,x,w]

theorem pair_support {G : Job s → Job s → Prop} (h : Supports (family s) univ G)
    (i j : Fin s) : G (.inl i) (.inr j) := by
  let F := pair (i,j)
  have p := h F ⟨(i,j),rfl⟩ (.inl i) (by simp [F,pair]) (.inr j) (by simp [F,pair])
  by_contra fail
  have only (v : Job s) (walk : ReflTransGen
      (fun a b => G a b ∧ b ∈ F ∩ univ) (Sum.inl i) v) : v = Sum.inl i := by
    induction walk with
    | refl => rfl
    | @tail a b _ e ih =>
      obtain ⟨g,u⟩ := e
      simp only [F,pair,mem_inter,mem_insert,mem_singleton] at u
      rcases u.1 with eq|eq
      · exact eq
      · rw [ih,eq] at g
        exact False.elim (fail g)
  exact Sum.inr_ne_inl (only _ p)

def crosses (G : Job s → Job s → Prop) :=
  (univ : Finset (Tip s)).filter (fun e => G (.inl e.1) (.inr e.2))

theorem full_bipartite {G : Job s → Job s → Prop} (h : Supports (family s) univ G) :
    (crosses G).card = s^2 := by
  have eq : crosses G = univ := by
    ext e
    simp [crosses,pair_support h]
  rw [eq,card_univ]
  simp [Tip,sq]

theorem frequency_two (s : ℕ) : ∀ W ∈ family s, W.card = 2 := by
  rintro _ ⟨e,rfl⟩
  simp [pair]

theorem unbounded_density (M : ℕ) : ∃ s : ℕ, 2 ≤ s ∧
    (∀ W ∈ family s, W.card = 2) ∧
    (∀ G, Supports (family s) univ G → M * Fintype.card (Job s) < (crosses G).card) := by
  refine ⟨2*M+2,by omega,frequency_two _,?_⟩
  intro G g
  rw [full_bipartite g]
  simp only [Job,Fintype.card_sum,Fintype.card_fin]
  nlinarith

theorem extended_support (big : 2 ≤ s) (J : Job s → Set (Tip s)) (h : enlarges J)
    (G : Job s → Job s → Prop)
    (support : Supports (Set.range (fun e => univ.filter (fun v => e ∈ J v))) univ G) :
    (crosses G).card = s^2 := by
  have eq : (fun e => univ.filter (fun v => e ∈ J v)) = pair := by
    funext e
    ext v
    rw [no_gain big h]
    simp [incident]
  rw [eq] at support
  exact full_bipartite support

end SmallCover.Draft.Obstruction
