import SmallCover.Draft.Reduction

/-! Geometric anchoring for arbitrary finite block sets in mesh units. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh
open Gadgets
abbrev Addr := ℤ × ℤ
abbrev Signal := Addr → ℤ
def len (m : ℤ) := 2*m*m
def mid (m : ℤ) := m*m
def pt (m : ℤ) (a : Addr) (s t : ℤ) : Addr :=
  (a.1*len m + s,a.2*len m + t)
def realPt (a : Addr) : Plane := (a.1,a.2)
def zone (m : ℤ) (u x : ℤ) := u ≤ x ∧ x < u + len m
def hit (m : ℤ) (a p : Addr) := zone m a.1 p.1 ∧ zone m a.2 p.2
def control (m : ℤ) (s t : ℤ) :=
  (s = mid m ∧ (t = mid m ∨ t = m ∨ t = len m - m - 1)) ∨
  (t = mid m ∧ (s = m ∨ s = len m - m - 1))
def anchors (m : ℤ) (B : Finset Addr) : Set Addr :=
  {p | ∃ a ∈ B, ∃ s t, control m s t ∧ pt m a s t = p}
def PointCover (m : ℤ) (K : ℕ) (X : Set Addr) :=
  ∃ u : Fin K → Plane, ∀ p ∈ X, ∃ i, Half (len m) (u i) (realPt p)
def assigned (m : ℤ) (B : Finset Addr) (f : Addr → Addr) (p : Addr) :=
  ∃ a ∈ B, hit m (f a) p
def bounded (m : ℤ) (B : Finset Addr) (x y : Signal) :=
  ∀ a ∈ B, -m ≤ x a ∧ x a ≤ m ∧ -m ≤ y a ∧ y a ≤ m
def place (m : ℤ) (x y : Signal) (a : Addr) := pt m a (x a) (y a)
def coversAt (m : ℤ) (B : Finset Addr) (x y : Signal) (p : Addr) :=
  assigned m B (place m x y) p

variable {m : ℤ} {B : Finset Addr} {x y : Signal} {X : Set Addr}

theorem scale_bounds (hm : 4 ≤ m) :
    2*m + 3 ≤ mid m ∧ len m = 2*mid m ∧ 0 < len m := by
  unfold len mid
  constructor
  · nlinarith
  exact ⟨by ring,by nlinarith⟩

theorem snapped {u : Plane} {p : Addr} (h : Half (len m) u (realPt p)) :
    hit m (⌈u.1⌉,⌈u.2⌉) p := by
  have a := snap (x:=p.1) (D:=len m) h.1 h.2.1
  have b := snap (x:=p.2) (D:=len m) h.2.2.1 h.2.2.2
  exact ⟨⟨a.1,by dsimp; omega⟩,⟨b.1,by dsimp; omega⟩⟩

theorem real_hit {a p : Addr} (h : hit m a p) : Half (len m) (realPt a) (realPt p) := by
  rcases h with ⟨⟨hl,hr⟩,hb,ht⟩
  simp only [Half,realPt]
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hr,by exact_mod_cast hb,by exact_mod_cast ht⟩

theorem same_index (hm : 4 ≤ m) {u i j : ℤ}
    (h : zone m u (i*len m + mid m)) (g : zone m u (j*len m + mid m)) : i = j := by
  have hp := (scale_bounds hm).2.2.le
  unfold zone at *
  rcases lt_trichotomy i j with lt|eq|gt
  · linarith [mul_le_mul_of_nonneg_right (show i+1 ≤ j by omega) hp]
  · exact eq
  · linarith [mul_le_mul_of_nonneg_right (show j+1 ≤ i by omega) hp]

/-- Even nonaligned squares covering all roots have to be in bijection
with the occupied addresses after rounding. The rest of X remains covered. -/
theorem root_matching (hm : 4 ≤ m) (hX : anchors m B ⊆ X)
    {K : ℕ} (hk : K ≤ B.card) (hc : PointCover m K X) :
    K = B.card ∧ ∃ f : Addr → Addr,
    (∀ a ∈ B, hit m (f a) (pt m a (mid m) (mid m))) ∧ ∀ p ∈ X, assigned m B f p := by
  obtain ⟨u,hu⟩ := hc
  let g (i : Fin K) : Addr := (⌈(u i).1⌉,⌈(u i).2⌉)
  have has (a : B) : ∃ i, hit m (g i) (pt m a.val (mid m) (mid m)) := by
    obtain ⟨i,hi⟩ := hu _ (hX ⟨a,a.property,_,_,Or.inl ⟨rfl,Or.inl rfl⟩,rfl⟩)
    exact ⟨i,snapped hi⟩
  choose key good using has
  have inj : Function.Injective key := by
    intro a b h
    have ha := good a
    rw [h] at ha
    exact Subtype.ext (Prod.ext (same_index hm ha.1 (good b).1) (same_index hm ha.2 (good b).2))
  have eq : B.card = K := le_antisymm (by simpa using Fintype.card_le_of_injective _ inj) hk
  have onto := ((Fintype.bijective_iff_injective_and_card key).mpr ⟨inj,by simp [eq]⟩).2
  let f (a : Addr) : Addr := if h : a ∈ B then g (key ⟨a,h⟩) else (0,0)
  refine ⟨eq.symm,f,fun a ha => ?_,?_⟩
  · simpa only [f,dif_pos ha] using good ⟨a,ha⟩
  intro p hp
  obtain ⟨i,hi⟩ := hu _ hp
  obtain ⟨a,rfl⟩ := onto i
  exact ⟨a,a.property,by simpa only [f,dif_pos a.property] using (show hit m (g (key a)) p from snapped hi)⟩

theorem row_bounds (hm : 4 ≤ m) {a : Addr} (ha : a ∈ B) (f : Addr → Addr)
    (root : ∀ v ∈ B, hit m (f v) (pt m v (mid m) (mid m)))
    (serves : ∀ p ∈ anchors m B, assigned m B f p) :
    -m ≤ (f a).1 - a.1*len m ∧ (f a).1-a.1*len m ≤ m := by
  let S := (B.filter fun v => v.2 = a.2).image Prod.fst
  let u := fun i => (f (i,a.2)).1-i*len m
  have row (i : ℤ) : i ∈ S ↔ (i,a.2) ∈ B := by
    constructor
    · intro hi
      obtain ⟨⟨j,k⟩,hv,he⟩ := Finset.mem_image.mp hi
      obtain ⟨hb,hk⟩ := Finset.mem_filter.mp hv
      dsimp only at he hk
      subst j k
      exact hb
    · exact fun h => Finset.mem_image.mpr ⟨(i,a.2),Finset.mem_filter.mpr ⟨h,rfl⟩,rfl⟩
  have r (i) (hi : i ∈ S) : -m*m < u i ∧ u i ≤ m*m := by
    have h := (root _ ((row i).mp hi)).1
    simp only [zone,pt,mid,len] at h
    dsimp [u,len]
    constructor <;> linarith
  have p (i) (hi : i ∈ S) (d) (hd : d = m ∨ d = len m - m - 1) :
      ∃ j ∈ S, reach (2*m*m) u j (i*(2*m*m)+d) := by
    obtain ⟨⟨j,k⟩,hj,h⟩ := serves _ ⟨(i,a.2),(row i).mp hi,d,mid m,Or.inr ⟨rfl,hd⟩,rfl⟩
    have eq : k = a.2 := same_index hm (root _ hj).2 h.2
    subst k
    refine ⟨j,(row j).mpr hj,?_⟩
    have hx := h.1
    simp only [pt,zone,len] at hx
    simp only [reach,u,len]
    omega
  exact controls m hm S u r (fun i hi => p i hi _ (Or.inl rfl))
    (fun i hi => by simpa only [len, ← add_sub_assoc] using p i hi _ (Or.inr rfl)) a.1 ((row _).mpr ha)

theorem own (hm : 4 ≤ m) (bounds : bounded m B x y) (a : Addr) (ha : a ∈ B)
    (s t : ℤ) (hc : control m s t) : hit m (place m x y a) (pt m a s t) := by
  have := scale_bounds hm
  have := bounds a ha
  unfold control at hc
  simp only [place,hit,zone,pt]
  omega

theorem anchoring (hm : 4 ≤ m) (hX : anchors m B ⊆ X) {K : ℕ} (hk : K ≤ B.card)
    (hc : PointCover m K X) :
    K = B.card ∧ ∃ x y, bounded m B x y ∧ (∀ p ∈ X, coversAt m B x y p) ∧
      ∀ a ∈ B, ∀ s t, control m s t → hit m (place m x y a) (pt m a s t) := by
  obtain ⟨eq,f,hr,hf⟩ := root_matching hm hX hk hc
  have hg := fun p hp => hf p (hX hp)
  let x : Signal := fun a => (f a).1-a.1*len m
  let y : Signal := fun a => (f a).2-a.2*len m
  have bounds : bounded m B x y := by
    intro a ha
    let T := B.image Prod.swap
    let g := fun v : Addr => (f v.swap).swap
    have gr (v) (hv : v ∈ T) : hit m (g v) (pt m v (mid m) (mid m)) := by
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
      exact ⟨(hr w hw).2,(hr w hw).1⟩
    have gc (p) (hp : p ∈ anchors m T) : assigned m T g p := by
      obtain ⟨v,hv,s,t,hst,rfl⟩ := hp
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
      have hts : control m t s := by unfold control at *; tauto
      obtain ⟨j,hj,h⟩ := hg _ ⟨w,hw,t,s,hts,rfl⟩
      exact ⟨j.swap,Finset.mem_image_of_mem _ hj,h.2,h.1⟩
    obtain ⟨hl,hr'⟩ := row_bounds hm ha f hr hg
    exact ⟨hl,hr',row_bounds hm (a:=a.swap) (B:=T) (Finset.mem_image_of_mem _ ha) g gr gc⟩
  have he : place m x y = f := by
    funext a
    simp [place,x,y,pt]
  exact ⟨eq,x,y,bounds,by simpa only [coversAt,he] using hf, own hm bounds⟩

theorem encode (h : ∀ p ∈ X, coversAt m B x y p) : PointCover m B.card X := by
  let e : B ≃ Fin B.card := Fintype.equivFinOfCardEq (Fintype.card_coe B)
  refine ⟨fun i => realPt (place m x y (e.symm i).val),?_⟩
  intro p hp
  obtain ⟨a,ha,hh⟩ := h p hp
  exact ⟨e ⟨a,ha⟩,by simpa using real_hit hh⟩
end SmallCover.Draft.Mesh
