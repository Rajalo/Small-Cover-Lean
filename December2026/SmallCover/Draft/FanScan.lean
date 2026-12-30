import SmallCover.Draft.FanRows

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars.Fans
set_option maxHeartbeats 2000000

open Set Grid Events

variable {J : Type} (R : J → Row) (rows : List J) (j : J)
    (ok : (J → AffineSign) → Bool)
def below (a b : Sample) := rows.all fun i =>
  decide (tag R b i = .zero ∨ tag R b i = tag R a i)
def lower (a b : Sample) :=
  below R rows a b && !(below R rows b a)
def onSkin (p : Sample) :=
  ok (tag R p) && (pts R rows j).toList.any
    (fun q => !(ok (tag R q)) && below R rows q p)
def allTriples (T : Finset Sample) : Finset Triple :=
  (T ×ˢ (T ×ˢ T)).image (fun z => ![z.1,z.2.1,z.2.2])
def output :=
  ((allTriples (pts R rows j)).filter fun p =>
    (onSkin R rows j ok (p 0) && lower R rows (p 0) (p 1) && lower R rows (p 1) (p 2)) =
      true).toList

theorem all_count (T : Finset Sample) : (allTriples T).card ≤ T.card^3 := by
  unfold allTriples
  apply Finset.card_image_le.trans
  simp only [Finset.card_product];exact le_of_eq (by ring)
theorem all_mem (T : Finset Sample) (p : Triple) :
    p ∈ allTriples T ↔ p 0 ∈ T ∧ p 1 ∈ T ∧ p 2 ∈ T := by
  constructor
  · intro h
    obtain ⟨⟨a,b,c⟩,m,rfl⟩ := Finset.mem_image.mp h
    exact ⟨(Finset.mem_product.mp m).1,Finset.mem_product.mp (Finset.mem_product.mp m).2⟩
  rintro ⟨a,b,c⟩
  exact Finset.mem_image.mpr ⟨(p 0,p 1,p 2),Finset.mem_product.mpr ⟨a,
    Finset.mem_product.mpr ⟨b,c⟩⟩,by funext i;fin_cases i <;> rfl⟩

theorem output_count : (output R rows j ok).length ≤ (4*(2*rows.length+1)^3)^3 := by
  rw [output,Finset.length_toList]
  exact (Finset.card_filter_le _ _).trans
    ((all_count _).trans (Nat.pow_le_pow_left (sample_count R rows j) 3))

theorem output_height {W : ℕ} (size : ∀ i, (R i).sized W) :
    inputHeight (output R rows j ok).get (616*W+248) := by
  apply get_sizes
  intro p m i k
  obtain ⟨a,b,c⟩ := (all_mem _ p).mp (Finset.mem_filter.mp (Finset.mem_toList.mp m)).1
  have g : p i ∈ pts R rows j := by fin_cases i <;> assumption
  exact ((sample_time R rows j size).2 _ g k).num_den

variable {R rows j ok} {P : Set Space}
def represents (R : J → Row) (ok : (J → AffineSign) → Bool) (P : Set Space) :=
  ∀ x, ok (key (atlas R) x) = true ↔ x ∈ P
theorem represents.signs (h : represents R ok P) : marked (atlas R) P := by
  intro x y e
  rw [← h x,← h y,e]

theorem neg_true (b : Bool) : (!b) = true ↔ ¬b = true := by cases b <;> simp

theorem lower_iff (all : ∀ i, i ∈ rows) (p q : Sample) :
    lower R rows p q = true ↔ drop (atlas R) (pt p) (pt q) := by
  have aux (a b) : below R rows a b = true ↔ down (atlas R) (pt a) (pt b) := by
    simp only [below,List.all_eq_true,decide_eq_true_eq,all,true_implies,tag_eq,down,SignFace]
  simp only [lower,Bool.and_eq_true,neg_true,aux]
  unfold drop
  refine and_congr_right fun g => ⟨fun v e => v ?_,fun v z => v (g.anti z)⟩
  unfold down
  rw [e];exact base

theorem below_iff (all : ∀ i, i ∈ rows) (p q : Sample) :
    below R rows p q = true ↔ down (atlas R) (pt p) (pt q) := by
  simp only [below,List.all_eq_true,decide_eq_true_eq,all,true_implies,tag_eq,down,SignFace]

variable [Finite J]
theorem skin_iff (all : ∀ i, i ∈ rows) (h : represents R ok P) (cl : IsClosed P)
    (p : Sample) : onSkin R rows j ok p = true ↔ pt p ∈ frontier P := by
  rw [onSkin,Bool.and_eq_true,tag_eq,h _,h.signs.rim cl,List.any_eq_true]
  refine and_congr_right fun _ => ?_
  simp only [Finset.mem_toList,Bool.and_eq_true,neg_true,tag_eq,below_iff all]
  constructor
  · rintro ⟨q,_,m,t⟩
    exact ⟨pt q,fun g => m ((h _).mpr g),t⟩
  rintro ⟨y,hy,g⟩
  obtain ⟨_,⟨q,m,rfl⟩,e⟩ := (sample_correct R rows j all).pick y
  refine ⟨q,m,?_,?_⟩
  · rw [← e]; exact fun z => hy ((h _).mp z)
  unfold down
  rw [← e];exact g

theorem output_mesh (all : ∀ i, i ∈ rows) (h : represents R ok P) (cp : IsCompact P)
    (reg : closure (interior P) = P) : Complex3.MeshOf (output R rows j ok) P := by
  apply mesh (sample_correct R rows j all) ((pts R rows j).finite_toSet.image pt)
    (image_subset_range pt _) h.signs cp reg _ (Finset.nodup_toList _)
  intro p
  have sm (q : Sample) : pt q ∈ sampleSet R rows j ↔ q ∈ pts R rows j :=
    pt_inj.mem_set_image
  simp only [output,Finset.mem_toList,Finset.mem_filter,all_mem,Bool.and_eq_true,
    skin_iff all h cp.isClosed,lower_iff all,wanted]
  constructor
  · rintro ⟨⟨a,b,c⟩,⟨m,u⟩,v⟩
    exact ⟨⟨(sm _).mpr a,(sm _).mpr b,(sm _).mpr c,u,v⟩,m⟩
  rintro ⟨⟨a,b,c,u,v⟩,m⟩
  exact ⟨⟨(sm _).mp a,(sm _).mp b,(sm _).mp c⟩,⟨m,u⟩,v⟩
end SmallCover.Draft.Stars.Fans

