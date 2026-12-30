import SmallCover.Draft.MinorWalk

/-! Disjoint branch sets, center-to-center witnesses and deletion of
other branches met by witnesses. A retained support may route a step
back and forth between the two endpoint sets. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Density
open Finset Relation Exchange
set_option maxHeartbeats 1400000
variable {C V E : Type*} [DecidableEq C] {N : Set (Finset C)}
  {X Y U W R : Finset C} {x y z : C} {m n r d : ℕ}

variable [DecidableEq V]

structure Shallow (N : Set (Finset C)) (V E : Type*) [DecidableEq V] (r : ℕ) where
  sets : V → Finset C
  center : V → C
  src : E → V
  dst : E → V
  apart : ∀ u v, u ≠ v → Disjoint (sets u) (sets v)
  radius : ∀ v, radiusAtMost N (sets v) (center v) r
  distinct : ∀ e, src e ≠ dst e
  simple : Function.Injective (fun e => ({src e,dst e} : Finset V))
  touch : ∀ e, ∃ x ∈ sets (src e), ∃ y ∈ sets (dst e), ∃ F ∈ N, x ∈ F ∧ y ∈ F

variable (J : Shallow N V E r)

def Shallow.ends (J : Shallow N V E r) (e : E) : Finset V := {J.src e,J.dst e}
def Shallow.zone (J : Shallow N V E r) (e : E) := J.sets (J.src e) ∪ J.sets (J.dst e)

theorem Shallow.witnesses (e : E) : ∃ n ≤ 2*r+1, ∃ W,
    Walk N (J.zone e) (J.center (J.src e)) (J.center (J.dst e)) n W :=
  witness_bridge (J.radius _) (J.radius _) (J.touch e)

theorem Shallow.zone_disjoint (e f : E) (dis : Disjoint (J.ends e) (J.ends f)) :
    Disjoint (J.zone e) (J.zone f) := by
  have g (u v : V) (a : u ∈ J.ends e) (b : v ∈ J.ends f) :
      Disjoint (J.sets u) (J.sets v) :=
    J.apart u v (fun eq => disjoint_left.mp dis a (eq.symm ▸ b))
  simp only [Shallow.zone,disjoint_union_left,disjoint_union_right]
  exact ⟨⟨g _ _ (by simp [Shallow.ends]) (by simp [Shallow.ends]),
    g _ _ (by simp [Shallow.ends]) (by simp [Shallow.ends])⟩,
    g _ _ (by simp [Shallow.ends]) (by simp [Shallow.ends]),
    g _ _ (by simp [Shallow.ends]) (by simp [Shallow.ends])⟩

theorem Shallow.no_third (e : E) (v : V) (nv : v ∉ J.ends e) :
    J.center v ∉ J.zone e := by
  intro h
  simp only [Shallow.ends,mem_insert,mem_singleton,not_or] at nv
  rcases mem_union.mp h with g|g
  · exact disjoint_left.mp (J.apart v _ nv.1) (J.radius v).1 g
  · exact disjoint_left.mp (J.apart v _ nv.2) (J.radius v).1 g

variable [Fintype V]

def Shallow.other (J : Shallow N V E r) (e : E) (U : Finset C) :=
  univ.filter fun v => v ∉ J.ends e ∧ ∃ x ∈ J.sets v, x ∈ U

theorem Shallow.other_count (e : E) (U : Finset C) : (J.other e U).card ≤ U.card := by
  let T := J.other e U
  have get (v : ↥T) : ∃ x ∈ J.sets v.val, x ∈ U := (mem_filter.mp v.property).2.2
  choose f g h using get
  have inj : Function.Injective (fun v : ↥T => (⟨f v,h v⟩ : ↥U)) := by
    intro a b eq
    apply Subtype.ext
    have t : f a = f b := congrArg Subtype.val eq
    by_contra ne
    exact disjoint_left.mp (J.apart _ _ ne) (g a) (t.symm ▸ g b)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ inj

theorem Shallow.clear (e : E) (U : Finset C) (f : V → Bool)
    (g : Event (J.ends e) (J.other e U) f) :
    let R := (univ.filter fun v => f v = true).biUnion J.sets
    J.zone e ⊆ R ∧ U ∩ R ⊆ J.zone e := by
  constructor
  · intro x hx
    rcases mem_union.mp hx with u|u
    · exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,(g _).1 (by simp [Shallow.ends])⟩,u⟩
    · exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,(g _).1 (by simp [Shallow.ends])⟩,u⟩
  intro x hx
  obtain ⟨xu,xr⟩ := mem_inter.mp hx
  obtain ⟨v,vf,xv⟩ := mem_biUnion.mp xr
  have h : v ∈ J.ends e := by
    by_contra nv
    have z := (g v).2 (mem_filter.mpr ⟨mem_univ _,nv,x,xv,xu⟩)
    exact Bool.false_ne_true (z.symm.trans (mem_filter.mp vf).2)
  simp only [Shallow.ends,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl
  · exact mem_union.mpr (.inl xv)
  · exact mem_union.mpr (.inr xv)

end SmallCover.Draft.Density
