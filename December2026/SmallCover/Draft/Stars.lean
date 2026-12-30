import SmallCover.Imports
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card

/-! Section 3. Tube transitions, the incidence graph, geometric margins,
extraction and amplification. The existence of a polynomial-size rational
thickening with the required contact conditions is a separate obligation. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars

/-- A finite closed tube cover of a connected set preserves every label
invariant on its visible endpoints. Applying this to the predicate of
reachability from a tip gives an actual walk (see trace below). -/
theorem propagate {X I N V : Type*} [TopologicalSpace X] [Fintype I]
    {K : Set X} (hc : IsPreconnected K) (tube : I → Set X)
    (closed : ∀ i, IsClosed (tube i)) (cov : K ⊆ ⋃ i, tube i)
    (ends : I → N → Prop)
    (joint : ∀ i j x, x ∈ K → x ∈ tube i → x ∈ tube j → i ≠ j →
      ∃ w, ends i w ∧ ends j w)
    (label : N → V) (inv : ∀ i u v, ends i u → ends i v → label u = label v)
    {i j : I} (hi : (K ∩ tube i).Nonempty) (hj : (K ∩ tube j).Nonempty)
    {u v : N} (hu : ends i u) (hv : ends j v) : label u = label v := by
  let ok (a : I) := ∃ n, ends a n ∧ label n = label u
  let F (p : I → Prop) := ⋃ a ∈ Finset.univ.filter p, tube a
  have hF (p : I → Prop) : IsClosed (F p) := isClosed_biUnion_finset fun a _ => closed a
  have mem (p : I → Prop) (x : X) : x ∈ F p ↔ ∃ a, p a ∧ x ∈ tube a := by
    simp [F]
  have h0 : ok i := ⟨u,hu,rfl⟩
  suffices hh : ok j by
    obtain ⟨n,hn,he⟩ := hh
    exact he.symm.trans (inv _ _ _ hn hv)
  by_contra h1
  let bad := fun a => ¬ ok a
  have hs : K ⊆ F ok ∪ F bad := by
    intro x hx
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (cov hx)
    by_cases h : ok a
    · exact Or.inl ((mem _ _).mpr ⟨a,h,ha⟩)
    exact Or.inr ((mem _ _).mpr ⟨a,h,ha⟩)
  obtain ⟨x,hx,hxt⟩ := hi
  obtain ⟨y,hy,hyt⟩ := hj
  obtain ⟨z,hz,hg,hb⟩ := isPreconnected_closed_iff.mp hc _ _ (hF _) (hF _) hs
    ⟨x,hx,(mem _ _).mpr ⟨i,h0,hxt⟩⟩ ⟨y,hy,(mem _ _).mpr ⟨j,h1,hyt⟩⟩
  obtain ⟨a,ha,hza⟩ := (mem _ _).mp hg
  obtain ⟨b,hb,hzb⟩ := (mem _ _).mp hb
  have hab : a ≠ b := fun e => hb (e ▸ ha)
  obtain ⟨w,hwa,hwb⟩ := joint a b z hz hza hzb hab
  obtain ⟨n,hn,he⟩ := ha
  exact hb ⟨w,hwb,(inv _ _ _ hwa hn).trans he⟩

theorem trace {X I N : Type*} [TopologicalSpace X] [Fintype I]
    {K : Set X} (hc : IsPreconnected K) (tube : I → Set X)
    (closed : ∀ i, IsClosed (tube i)) (cov : K ⊆ ⋃ i, tube i)
    (ends : I → N → Prop)
    (joint : ∀ i j x, x ∈ K → x ∈ tube i → x ∈ tube j → i ≠ j →
      ∃ w, ends i w ∧ ends j w)
    {i j : I} (hi : (K ∩ tube i).Nonempty) (hj : (K ∩ tube j).Nonempty)
    {u v : N} (hu : ends i u) (hv : ends j v) :
    Relation.ReflTransGen (fun a b => ∃ k, ends k a ∧ ends k b) u v := by
  let R (a b : N) := ∃ k, ends k a ∧ ends k b
  let L := Relation.ReflTransGen R u
  have inv (k : I) (a b : N) (ha : ends k a) (hb : ends k b) : L a = L b := by
    apply propext
    exact ⟨fun h => h.tail ⟨k,ha,hb⟩,fun h => h.tail ⟨k,hb,ha⟩⟩
  have he := propagate hc tube closed cov ends joint L inv hi hj hu hv
  exact he.mp (show L u from .refl)

abbrev Class := Fin 3 → ℕ
inductive Node (E V : Type)
  | tip (e : E)
  | junction (e : E)
  | turn (e : E) (c : Class) (i : ℕ)
  | hub (c : Class) (v : V)
  | remote (c : Class) (d : Fin 3)

variable {E V : Type} (H : E → Class → V)
open Node

/-- The eight internal vertices of a three-stage path are indexed 1 to 8.
The two intermediate returns to the junction's nominal position are private. -/
inductive Step : Node E V → Node E V → Prop
  | stem (e) : Step (tip e) (junction e)
  | first (e c) : Step (junction e) (turn e c 1)
  | next (e c i) : Step (turn e c i) (turn e c (i+1))
  | last (e c) : Step (turn e c 8) (hub c (H e c))
  | spoke (e c d) : Step (turn e c (3*d.val+2)) (remote c d)

variable (seen : Node E V → Prop)
def through (e : E) (c : Class) (i : ℕ) :=
  ∀ j, 1 ≤ j → j ≤ i → seen (turn e c j)

def color (c₀ : Class) (v₀ : V) : Node E V → V
  | tip e | junction e => H e c₀
  | turn e c i => if through seen e c i then H e c₀ else H e c
  | hub _ v => v
  | remote _ _ => v₀

theorem invariant (c₀ : Class) (v₀ : V)
    (noRemote : ∀ c d, ¬seen (remote c d))
    (unique : ∀ e c, through seen e c 8 → c = c₀)
    {u v : Node E V} (edge : Step H u v) (hv : seen v) :
    color H seen c₀ v₀ u = color H seen c₀ v₀ v := by
  cases edge with
  | stem => rfl
  | first e c =>
    have h : through seen e c 1 := by
      intro j hj hj'
      obtain rfl : j = 1 := by omega
      exact hv
    simp [color,h]
  | next e c i =>
    have h : through seen e c (i+1) ↔ through seen e c i := by
      refine ⟨fun hh j hj hj' => hh j hj (by omega), ?_⟩
      intro hh j hj hj'
      by_cases he : j = i+1
      · exact he.symm ▸ hv
      exact hh j hj (by omega)
    simp only [color,h]
  | last e c =>
    simp only [color]
    split
    · next h => rw [unique e c h]
    · rfl
  | spoke e c d => exact (noRemote c d hv).elim

def start (ε : ℝ) (i : ℕ) : ℝ := -5/8 + 4*i*ε

theorem separation {ε lo hi : ℝ} (hp : 0 < ε) (width : hi-lo ≤ 1+ε+2*(ε/100))
    {i j : ℕ} (low : lo ≤ start ε i + ε/100)
    (high : start ε j + 1-ε-ε/100 ≤ hi) : j ≤ i := by
  by_contra! h
  have hh : (i : ℝ)+1 ≤ j := by exact_mod_cast h
  unfold start at *
  nlinarith [mul_le_mul_of_nonneg_right hh hp.le]

/-- Coordinate constraints on just the visible turns suffice. -/
theorem single_class {ε : ℝ} (hp : 0 < ε) (lo hi : Fin 3 → ℝ)
    (width : ∀ d, hi d-lo d ≤ 1+ε+2*(ε/100))
    (lows : ∀ e c (d : Fin 3), seen (turn e c (3*d.val+1)) → lo d ≤ start ε (c d)+ε/100)
    (highs : ∀ e c (d : Fin 3), seen (turn e c (3*d.val+2)) →
      start ε (c d)+1-ε-ε/100 ≤ hi d) :
    ∃ c₀, ∀ e c, through seen e c 8 → c = c₀ := by
  by_cases h : ∃ e c, through seen e c 8
  · obtain ⟨e,c,hc⟩ := h
    refine ⟨c, fun f a ha => funext fun d => ?_⟩
    have hd := d.isLt
    exact le_antisymm (separation hp (width d) (lows e c d (hc _ (by omega) (by omega)))
      (highs f a d (ha _ (by omega) (by omega))))
      (separation hp (width d) (lows f a d (ha _ (by omega) (by omega)))
        (highs e c d (hc _ (by omega) (by omega))))
  exact ⟨fun _ => 0,fun e c hc => (h ⟨e,c,hc⟩).elim⟩

theorem exclude_remote {ε : ℝ} (he : ε ≤ 1/16) :
    1+ε+2*(ε/100) < 9/8-2*(ε/100) := by linarith

/-- The same color works simultaneously for all tips, including when no
whole incidence is visible. The trace need not be a simple path. -/
theorem star {X I : Type} [TopologicalSpace X] [Fintype I]
    {K : Set X} (hc : IsPreconnected K) (tube : I → Set X)
    (closed : ∀ i, IsClosed (tube i)) (cov : K ⊆ ⋃ i, tube i)
    (ends : I → Node E V → Prop)
    (joint : ∀ i j x, x ∈ K → x ∈ tube i → x ∈ tube j → i ≠ j →
      ∃ w, ends i w ∧ ends j w)
    (vis : ∀ i u, ends i u → seen u)
    (graph : ∀ i u v, ends i u → ends i v → u = v ∨ Step H u v ∨ Step H v u)
    (noRemote : ∀ c d, ¬seen (remote c d))
    (unique : ∃ c₀, ∀ e c, through seen e c 8 → c = c₀)
    (met : Set E) (ne : met.Nonempty)
    (stem : ∀ e ∈ met, ∃ i, (K ∩ tube i).Nonempty ∧ ends i (tip e)) :
    ∃ c v, ∀ e ∈ met, H e c = v := by
  obtain ⟨c,hc'⟩ := unique
  obtain ⟨e,he⟩ := ne
  obtain ⟨i,hi,hu⟩ := stem e he
  let L := color H seen c (H e c)
  have inv (k : I) (a b : Node E V) (ha : ends k a) (hb : ends k b) : L a = L b := by
    rcases graph k a b ha hb with rfl|h|h
    · rfl
    · exact invariant H seen c _ noRemote hc' h (vis _ _ hb)
    · exact (invariant H seen c _ noRemote hc' h (vis _ _ ha)).symm
  refine ⟨c,H e c,?_⟩
  intro f hf
  obtain ⟨j,hj,hv⟩ := stem f hf
  exact propagate hc tube closed cov ends joint L inv hj hi hv hu

def VC (S : Finset (Class × V)) : Prop := ∀ e, ∃ c, (c,H e c) ∈ S

theorem extract {J : Type} [Fintype J] (met : J → Set E)
    (covers : ∀ e, ∃ j, e ∈ met j)
    (stars : ∀ j, (met j).Nonempty → ∃ c v, ∀ e ∈ met j, H e c = v) :
    ∃ S, VC H S ∧ S.card ≤ Fintype.card J := by
  let A := {j : J // (met j).Nonempty}
  choose c v h using fun j : A => stars j j.property
  refine ⟨Finset.univ.image (fun j : A => (c j,v j)),?_,
    Finset.card_image_le.trans ?_⟩
  · intro e
    obtain ⟨j,hj⟩ := covers e
    let a : A := ⟨j,e,hj⟩
    exact ⟨c a,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,Prod.ext rfl (h a e hj).symm⟩⟩
  · rw [Finset.card_univ]
    exact Fintype.card_le_of_injective (fun j : A => j.val) Subtype.val_injective

theorem amplify {α β τ k : ℝ} (gap : α < β) (ht : 1 ≤ τ) :
    ∃ r : ℕ, 0 < r ∧ α * ((r : ℝ)*τ+3*k) < β * (r*τ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (3*α*k / (β-α))
  have h : 3*α*k < ((n : ℝ)+1)*(β-α) :=
    (div_lt_iff₀ (by linarith : 0 < β-α)).mp (by linarith)
  refine ⟨n+1,by omega,?_⟩
  push_cast
  have hp : 0 ≤ ((n : ℝ)+1)*(β-α) := mul_nonneg (by positivity) (sub_nonneg.mpr gap.le)
  nlinarith [mul_le_mul_of_nonneg_left ht hp]

theorem numeric_gap : (64:ℝ)/2 - 1 + 1/(2*64) = 31 + 1/128 := by norm_num
end SmallCover.Draft.Stars
