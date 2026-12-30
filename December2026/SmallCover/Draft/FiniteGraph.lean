import SmallCover.Draft.PlanarReduction

/-! Finite input graphs. Each unordered edge may be stored in either
order. Loops are ignored. Padding to four vertices creates isolated
vertices and does not affect cliques of size at least two. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh
open Set
set_option maxHeartbeats 1000000

open Gadgets
variable {m k : ℕ}
abbrev Edges (m : ℕ) := Finset (Fin m × Fin m)

def adjacent (E : Edges m) (u v : Fin m) :=
  u ≠ v ∧ ((u,v) ∈ E ∨ (v,u) ∈ E)

def finiteClique (E : Edges m) (k : ℕ) :=
  ∃ S : Finset (Fin m), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → adjacent E u v

def label (u : Fin m) : ℤ := (u.val:ℤ)+1
def graphOf (E : Edges m) (a b : ℤ) :=
  ∃ u v : Fin m, label u = a ∧ label v = b ∧ adjacent E u v

theorem label_injective : Function.Injective (label (m:=m)) := by
  intro u v h
  unfold label at h
  exact Fin.ext (by omega)

theorem loopless (E : Edges m) (a : ℤ) : ¬graphOf E a a := by
  rintro ⟨u,v,h,g,ne,_⟩
  exact ne (label_injective (h.trans g.symm))

theorem graph_symmetric (E : Edges m) {a b : ℤ} (h : graphOf E a b) : graphOf E b a := by
  obtain ⟨u,v,l,r,ne,w⟩ := h
  exact ⟨v,u,r,l,ne.symm,w.symm⟩

theorem padding (E : Edges m) (hk : 2 ≤ k) :
    Clique (graphOf E) (max m 4) k ↔ finiteClique E k := by
  constructor
  · rintro ⟨p,_,inj,h⟩
    have actual (i : Fin k) : ∃ v : Fin m, label v = p i := by
      obtain ⟨j,ne⟩ : ∃ j : Fin k, i ≠ j := by
        by_cases z : i.val = 0
        · exact ⟨⟨1,by omega⟩,fun e => by have := congrArg Fin.val e; dsimp at this; omega⟩
        · exact ⟨⟨0,by omega⟩,fun e => z (congrArg Fin.val e)⟩
      obtain ⟨u,v,g,_,_⟩ := h i j ne
      exact ⟨u,g⟩
    choose f hf using actual
    have fi : Function.Injective f := fun i j w =>
      inj ((hf i).symm.trans ((congrArg label w).trans (hf j)))
    refine ⟨Finset.univ.image f,by rw [Finset.card_image_of_injective _ fi,Finset.card_univ,Fintype.card_fin],?_⟩
    intro a ha b hb g
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨u,v,x,y,t⟩ := h i j (fun e => g (congrArg f e))
    have eu := label_injective (x.trans (hf i).symm)
    have ev := label_injective (y.trans (hf j).symm)
    exact eu ▸ ev ▸ t
  · rintro ⟨S,size,adj⟩
    let e : S ≃ Fin k := Fintype.equivFinOfCardEq (by simpa using size)
    let f (i : Fin k) := (e.symm i).val
    have fi : Function.Injective f := fun i j h => e.symm.injective (Subtype.ext h)
    refine ⟨label ∘ f,?_,label_injective.comp fi,?_⟩
    · intro i
      change 1 ≤ (↑(f i).val:ℤ)+1 ∧ (↑(f i).val:ℤ)+1 ≤ ↑(max m 4)
      omega
    · intro i j ne
      exact ⟨f i,f j,rfl,rfl,adj _ (e.symm i).property _ (e.symm j).property (fun h => ne (fi h))⟩

def fromGraph (E : Edges m) (k : ℕ) := output (graphOf E) (max m 4) k

theorem finite_reduction (E : Edges m) (hk : 2 ≤ k) :
    polygon (fromGraph E k) ∧ (blocks k).card ≤ (120*k+41)^2 ∧
    ((∃ L ≤ (blocks k).card, unitCover (fromGraph E k) L) ↔ finiteClique E k) ∧
    ((∃ L ≤ (blocks k).card, HasBoxes 1 (fromGraph E k) L) ↔ finiteClique E k) := by
  have m4 : 4 ≤ max m 4 := le_max_right .. 
  have hk' : 0 < k := by omega
  exact ⟨output_polygon _ m4 hk',budget k,
    (cover_iff_clique m4 hk' (loopless E)).trans (padding E hk),
    (boxes_iff_clique m4 hk' (loopless E)).trans (padding E hk)⟩

end SmallCover.Draft.Mesh
