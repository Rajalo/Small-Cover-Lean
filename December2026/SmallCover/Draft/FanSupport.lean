import SmallCover.Draft.FanCells

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars.Fans
set_option maxHeartbeats 2000000

open Set Grid Events
variable {J : Type} {D : Atlas J} {a b c d x y z : Space}

/-- A decomposition of a point into a positive combination of samples
from a descending chain of faces. The support omits zero coefficients. -/
inductive Path (D : Atlas J) (S : Set Space) : Space → Set Space → Prop
| one {a} : a ∈ S → Path D S a {a}
| more {a b x K} : a ∈ S → drop D a b → x ∈ openSegment ℝ a b →
    Path D S b K → Path D S x (insert a K)

variable {S K L : Set Space}
theorem no_head (u : drop D a b) (m : a ∈ openSegment ℝ a b) : False := by
  obtain ⟨r,s,_,hs,e,m⟩ := m
  have h : s • (b-a) = (0 : Space) := by
    have k : r • a + s • a = a := by rw [← add_smul,e,one_smul]
    rw [smul_sub,add_left_cancel (m.trans k.symm),sub_self]
  exact u.2 (congrArg _ (sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left hs.ne')).symm)

theorem wt (u : drop D a b) (h : down D a c)
    {r s t w : ℝ} (e : r+s=1) (f : t+w=1) (hw : 0 < w)
    (m : r • a+s • b = t • a+w • c) : t ≤ r := by
  obtain ⟨i,o,p⟩ := u.cut
  have k := congrArg (fun z => affineValue (D.f i) (D.b i) z) m
  dsimp only at k
  rw [affineValue_combo _ _ _ _ _ _ e,affineValue_combo _ _ _ _ _ _ f] at k
  change r * val D a i + s * val D b i = t * val D a i + w * val D c i at k
  rw [p,mul_zero,add_zero] at k
  have g : (key D a i).holds (val D a i) := here D a i
  have j := h.weak i
  cases q : key D a i <;> rw [q] at g j <;> simp only [AffineSign.holds,AffineSign.weak] at g j
  · by_contra! hn
    linarith [mul_lt_mul_of_neg_right hn g,mul_nonpos_of_nonneg_of_nonpos hw.le j]
  · exact (o g).elim
  by_contra! hn
  linarith [mul_lt_mul_of_pos_right hn g,mul_nonneg hw.le j]

theorem same_end (u : drop D a b) (v : drop D a c)
    (m : x ∈ openSegment ℝ a b) (n : x ∈ openSegment ℝ a c) : b = c := by
  obtain ⟨r,s,_,hs,e,rfl⟩ := m
  obtain ⟨t,w,_,hw,f,g⟩ := n
  have z := le_antisymm (wt u v.1 e f hw g.symm) (wt v u.1 f e hs g)
  subst t
  have we : w = s := by linarith
  subst w
  exact (smul_right_injective _ hs.ne' (add_left_cancel g)).symm

theorem Path.unique (inj : InjOn (key D) S)
    (p : Path D S x K) (q : Path D S x L) : K = L := by
  induction p generalizing L with
  | @one a ma =>
    cases q with
    | one => rfl
    | more g d v _ =>
      have e := inj ma g (level d.1 v)
      subst a
      exact (no_head d v).elim
  | @more a b x K ma d v _ ih =>
    cases q with
    | one g =>
      have e := inj g ma (level d.1 v)
      subst x
      exact (no_head d v).elim
    | @more y z _ L g h w r =>
      have e := inj g ma ((level h.1 w).symm.trans (level d.1 v))
      subst y
      have eq := same_end d h v w
      subst z
      rw [ih r]
theorem Path.contains (p : Path D S x K) : x ∈ convexHull ℝ K := by
  induction p with
  | one m => exact subset_convexHull ℝ _ (mem_singleton _)
  | @more a b x K _ _ v _ ih =>
    apply (convex_convexHull ℝ (insert a K)).segment_subset
      (subset_convexHull ℝ _ (mem_insert _ _)) (convexHull_mono (subset_insert a K) ih)
    exact openSegment_subset_segment _ _ _ v

end SmallCover.Draft.Stars.Fans

