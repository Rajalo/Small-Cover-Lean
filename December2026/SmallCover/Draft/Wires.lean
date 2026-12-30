import SmallCover.Draft.Incidence
/-! Geometric wire steps, including the reflected closed-tile convention. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh
open Gadgets

def Served (m : ℤ) (B : Finset Addr) (x y : Signal) (X : Set Addr) :=
  ∀ p ∈ X, coversAt m B x y p

def chain (m : ℤ) (f : ℤ → Addr) : Set Addr :=
  {p | ∃ d, -m ≤ d ∧ d < m ∧ f d = p}

def up (m i j : ℤ) := chain m (fun d => pt m (i,j) d d)
def down (m i j : ℤ) := chain m (fun d => pt m (i,j) d (-1-d))

def hRun (m j l r : ℤ) : Set Addr :=
  {p | ∃ i, l < i ∧ i ≤ r ∧ p ∈ chain m (hor m i j)}
def vRun (m i l r : ℤ) : Set Addr :=
  {p | ∃ j, l < j ∧ j ≤ r ∧ p ∈ chain m (ver m i j)}
def H (B : Finset Addr) (j l r : ℤ) := ∀ i, l ≤ i → i ≤ r → (i,j) ∈ B
def V (B : Finset Addr) (i l r : ℤ) := ∀ j, l ≤ j → j ≤ r → (i,j) ∈ B
def vacantUp (B : Finset Addr) (i j : ℤ) := (i-1,j) ∉ B ∧ (i,j-1) ∉ B
def vacantDown (B : Finset Addr) (i j : ℤ) := (i-1,j-1) ∉ B ∧ (i,j) ∉ B
def Up (B : Finset Addr) (i j : ℤ) :=
  (i-1,j-1) ∈ B ∧ (i,j) ∈ B ∧ vacantUp B i j
def Down (B : Finset Addr) (i j : ℤ) :=
  (i-1,j) ∈ B ∧ (i,j-1) ∈ B ∧ vacantDown B i j

variable {m i j l r : ℤ} {B : Finset Addr} {x y : Signal}

theorem chain_iff {f : ℤ → Addr} :
    Served m B x y (chain m f) ↔ ∀ d, -m ≤ d → d < m → coversAt m B x y (f d) := by
  refine ⟨fun h d h1 h2 => h _ ⟨d,h1,h2,rfl⟩,?_⟩
  rintro h _ ⟨d,h1,h2,rfl⟩
  exact h d h1 h2

theorem rise_iff (hm : 4 ≤ m) (h : bounded m B x y) (space : Up B i j) :
    Served m B x y (up m i j) ↔
    max (x (i,j)) (y (i,j)) ≤ min (x (i-1,j-1)) (y (i-1,j-1)) := by
  obtain ⟨ha,hb,hc,hd⟩ := space
  have h1 := h _ ha
  have h2 := h _ hb
  rw [up,chain_iff,← straight (m:=m) (by omega) (by omega)]
  unfold link
  refine forall_congr' fun d => forall_congr' fun hl => forall_congr' fun hr => ?_
  have nn : near m d := ⟨hl,by omega⟩
  rw [at_corner hm h i j nn nn]
  simp only [four,ha,hb,hc,hd,true_and,false_and,false_or,or_false]
  omega

theorem fall_iff (hm : 4 ≤ m) (h : bounded m B x y) (space : Down B i j) :
    Served m B x y (down m i j) ↔
    max (x (i,j-1)) (-y (i,j-1)) ≤ min (x (i-1,j)) (-y (i-1,j)) := by
  obtain ⟨ha,hb,hc,hd⟩ := space
  have h1 := h _ ha
  have h2 := h _ hb
  rw [down,chain_iff,← straight (m:=m) (by omega) (by omega)]
  unfold link
  refine forall_congr' fun d => forall_congr' fun hl => forall_congr' fun hr => ?_
  have nn : near m d := ⟨hl,by omega⟩
  have nn' : near m (-1-d) := by unfold near; omega
  rw [at_corner hm h i j nn nn']
  simp only [four,ha,hb,hc,hd,true_and,false_and,false_or,or_false]
  omega

theorem propagate_line (a : ℤ → ℤ) :
    (∀ i : ℤ, l < i → i ≤ r → a i ≤ a (i-1)) ↔
    ∀ i j, l ≤ i → i ≤ j → j ≤ r → a j ≤ a i := by
  constructor
  · intro h i j hi hij hj
    refine Int.le_induction (m:=i) (P:=fun n => n ≤ r → a n ≤ a i) (fun _ => le_rfl) ?_ j hij hj
    intro n hni ih hn
    have hv := h (n+1) (by omega) hn
    rw [add_sub_cancel_right] at hv
    exact hv.trans (ih (by omega))
  · intro h i hi hr
    exact h _ _ (by omega) (by omega) hr

theorem horizontal (hm : 4 ≤ m) (h : bounded m B x y) (space : H B j l r) :
    Served m B x y (hRun m j l r) ↔
      ∀ a b, l ≤ a → a ≤ b → b ≤ r → x (b,j) ≤ x (a,j) := by
  rw [← propagate_line (l:=l) (r:=r) (fun i => x (i,j))]
  have step (i) (hi : l < i) (hi' : i ≤ r) :
      Served m B x y (chain m (hor m i j)) ↔ x (i,j) ≤ x (i-1,j) := by
    have hl := space (i-1) (by omega) (by omega)
    have hr := space i (by omega) hi'
    rw [chain_iff,← straight (h _ hl).1 (h _ hr).2.1]
    unfold link
    refine forall_congr' fun d => forall_congr' fun hd => forall_congr' fun hd' => ?_
    rw [at_h hm h i j ⟨hd,by omega⟩]
    simp [hl,hr]
  constructor
  · intro H' i h1 h2
    exact (step i h1 h2).mp (fun p hp => H' p ⟨i,h1,h2,hp⟩)
  rintro H' p ⟨i,h1,h2,hp⟩
  exact (step i h1 h2).mpr (H' i h1 h2) p hp

theorem vertical (hm : 4 ≤ m) (h : bounded m B x y) (space : V B i l r) :
    Served m B x y (vRun m i l r) ↔
      ∀ a b, l ≤ a → a ≤ b → b ≤ r → y (i,b) ≤ y (i,a) := by
  rw [← propagate_line (l:=l) (r:=r) (fun j => y (i,j))]
  have step (j) (hj : l < j) (hj' : j ≤ r) :
      Served m B x y (chain m (ver m i j)) ↔ y (i,j) ≤ y (i,j-1) := by
    have hl := space (j-1) (by omega) (by omega)
    have hr := space j (by omega) hj'
    rw [chain_iff,← straight (h _ hl).2.2.1 (h _ hr).2.2.2]
    unfold link
    refine forall_congr' fun d => forall_congr' fun hd => forall_congr' fun hd' => ?_
    rw [at_v hm h i j ⟨hd,by omega⟩]
    simp [hl,hr]
  constructor
  · intro H' j h1 h2
    exact (step j h1 h2).mp (fun p hp => H' p ⟨j,h1,h2,hp⟩)
  rintro H' p ⟨j,h1,h2,hp⟩
  exact (step j h1 h2).mpr (H' j h1 h2) p hp

theorem union_iff {A C : Set Addr} :
    Served m B x y (A ∪ C) ↔ Served m B x y A ∧ Served m B x y C :=
  ⟨fun h => ⟨fun p hp => h p (Or.inl hp),fun p hp => h p (Or.inr hp)⟩,
   fun h p hp => hp.elim (h.1 p) (h.2 p)⟩
theorem single_iff {p : Addr} : Served m B x y {p} ↔ coversAt m B x y p :=
  ⟨fun h => h p rfl, by rintro h _ rfl; exact h⟩
end SmallCover.Draft.Mesh
