import SmallCover.Draft.WindowGroups

/-! Lemma 19. Run the ordinary color scans on a truncated neighborhood. After each color the radius of guaranteed agreement decreases by only one. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Grid
set_option maxHeartbeats 2200000

open Finset
abbrev Block := Index 3
def within (a b : Block) (r : ℕ) := ∀ j, |a j-b j| ≤ (r:ℤ)
theorem one_more {a b c : Block} {r : ℕ} (h : within a b r) (g : within b c 1) :
    within a c (r+1) := by
  intro j
  have l := h j
  have m := g j
  rw [abs_le] at l m ⊢
  omega

def zone (a : Block) (r : ℕ) : Finset Block :=
  univ.image fun f : Fin 3 → Fin (2*r+1) => fun i => a i - r + (f i).val
theorem zone_exact (a z : Block) (r : ℕ) : z ∈ zone a r ↔ within a z r := by
  constructor
  · intro h
    obtain ⟨f,_,rfl⟩ := mem_image.mp h
    intro i
    dsimp
    rw [abs_le]
    have := (f i).isLt
    omega
  · intro h
    have g (i) := abs_le.mp (h i)
    let f (i) : Fin (2*r+1) := ⟨(z i-a i+r).toNat,by have := g i; omega⟩
    exact mem_image.mpr ⟨f,mem_univ _,funext fun i => by have := g i; dsimp [f]; omega⟩
theorem zone_size (a : Block) (r : ℕ) : (zone a r).card ≤ (2*r+1)^3 :=
  card_image_le.trans (by simp [Fintype.card_fun])

attribute [local irreducible] zone

structure Scans (J : Type) where
  color : Block → Fin 8
  incident : Block → Finset J
  choose : Block → Finset J → Finset J
  valid : ∀ u A, choose u A ⊆ incident u
  near : ∀ u v j, j ∈ incident u → j ∈ incident v → within u v 1

variable {J : Type} [DecidableEq J] (G : Scans J)
def Scans.run (G : Scans J) (W : Finset Block) : ℕ → Finset J
  | 0 => ∅
  | t+1 =>
    let A := G.run W t
    A ∪ (W.filter fun u => (G.color u).val = t).biUnion
      (fun u => G.choose u (A ∩ G.incident u))

theorem local_agreement (a : Block) (W : Finset Block) (t : ℕ) :
    ∀ u, (∀ i, |a i-u i| + (t:ℤ) ≤ 8) →
      G.run W t ∩ G.incident u = G.run (W ∩ zone a 8) t ∩ G.incident u := by
  induction t with
  | zero => simp [Scans.run]
  | succ t ih =>
    intro u h
    have small (i) : |a i-u i| + (t:ℤ) ≤ 8 := by have := h i; omega
    have sub (j) (v) (hj : j ∈ G.incident u) (hv : j ∈ G.incident v) :
        v ∈ zone a 8 ∧ G.run W t ∩ G.incident v = G.run (W ∩ zone a 8) t ∩ G.incident v := by
      have dist (i) : |a i-v i| + (t:ℤ) ≤ 8 := by
        have p := h i
        have q := G.near u v j hj hv i
        rw [abs_le] at q
        have l : |a i-v i| ≤ |a i-u i| + 1 := by
          have := abs_le.mp (le_refl |a i-u i|)
          rw [abs_le]
          omega
        omega
      exact ⟨(zone_exact a v 8).mpr fun i => by have := dist i; omega,ih v dist⟩
    ext j
    simp only [Scans.run,mem_inter,mem_union,mem_biUnion,mem_filter]
    constructor
    · rintro ⟨old|⟨v,⟨hv,hc⟩,sel⟩,hj⟩
      · have q : j ∈ G.run (W ∩ zone a 8) t ∩ G.incident u := by rw [← ih u small]; exact mem_inter.mpr ⟨old,hj⟩
        exact ⟨.inl (mem_inter.mp q).1,hj⟩
      obtain ⟨vv,eq⟩ := sub j v hj (G.valid _ _ sel)
      exact ⟨.inr ⟨v,⟨⟨hv,vv⟩,hc⟩,eq ▸ sel⟩,hj⟩
    · rintro ⟨old|⟨v,⟨⟨hv,_⟩,hc⟩,sel⟩,hj⟩
      · have q : j ∈ G.run W t ∩ G.incident u := by rw [ih u small]; exact mem_inter.mpr ⟨old,hj⟩
        exact ⟨.inl (mem_inter.mp q).1,hj⟩
      obtain ⟨_,eq⟩ := sub j v hj (G.valid _ _ sel)
      exact ⟨.inr ⟨v,⟨hv,hc⟩,eq.symm ▸ sel⟩,hj⟩

theorem recover_incident (a : Block) (W : Finset Block) :
    G.run W 8 ∩ G.incident a = G.run (W ∩ zone a 8) 8 ∩ G.incident a :=
  local_agreement G a W 8 a (by simp)

omit [DecidableEq J] in
theorem halo (a : Block) {u v : Block} (hu : u ∈ zone a 8)
    (j : J) (h : j ∈ G.incident u) (g : j ∈ G.incident v) :
    v ∈ zone a 9 ∧ (zone a 9).card ≤ 19^3 :=
  ⟨(zone_exact a v 9).mpr (one_more (r:=8) ((zone_exact a u 8).mp hu) (G.near u v j h g)),zone_size a 9⟩

end SmallCover.Draft.Grid
