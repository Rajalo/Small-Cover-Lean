import SmallCover.Draft.FanSupport
import SmallCover.Draft.FanHull

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars.Fans
set_option maxHeartbeats 2000000

open Set Grid Events
variable {J : Type} {D : Atlas J} {a b c d x y z : Space}

structure Flag (D : Atlas J) (S : Set Space) (a b c : Space) : Prop where
  top : a ∈ S
  mid : b ∈ S
  bot : c ∈ S
  fst : drop D a b
  snd : drop D b c

variable {S : Set Space}
theorem parts (m : x ∈ segment ℝ a b) :
    x = a ∨ x = b ∨ x ∈ openSegment ℝ a b := by
  obtain ⟨u,v,gu,gv,e,rfl⟩ := m
  rcases gu.eq_or_lt with h|h
  · subst u; rw [show v=1 by linarith]; simp
  rcases gv.eq_or_lt with k|k
  · subst v; rw [show u=1 by linarith]; simp
  exact Or.inr (Or.inr ⟨u,v,h,k,e,rfl⟩)

theorem extend_path {K : Set Space} (m : a ∈ S) (u : drop D a b)
    (v : x ∈ segment ℝ a b) (p : Path D S b K) :
    ∃ L ⊆ insert a K, Path D S x L := by
  rcases parts v with rfl|rfl|h
  · exact ⟨_,singleton_subset_iff.mpr (mem_insert _ _),.one m⟩
  · exact ⟨K,subset_insert _ _,p⟩
  exact ⟨_,Subset.rfl,.more m u h p⟩

theorem Flag.path (g : Flag D S a b c) (m : x ∈ convexHull ℝ {a,b,c}) :
    ∃ L ⊆ ({a,b,c} : Set Space), Path D S x L := by
  obtain ⟨y,h,f⟩ := split_hull m
  obtain ⟨K,k,p⟩ := extend_path g.mid g.snd h (.one g.bot)
  have z : y ∈ closure (cell D b) :=
    (affineCell_convex _ _ _).closure.segment_subset (subset_closure (here D b))
      (closer.mpr g.snd.1) h
  obtain ⟨L,l,q⟩ := extend_path g.top (g.fst.further (closer.mp z)) f p
  exact ⟨L,l.trans (insert_subset_insert k),q⟩

theorem common (inj : InjOn (key D) S) (g : Flag D S a b c) (f : Flag D S x y z) :
    convexHull ℝ {a,b,c} ∩ convexHull ℝ {x,y,z} =
      convexHull ℝ (({a,b,c} : Set Space) ∩ {x,y,z}) := by
  refine Subset.antisymm ?_ (subset_inter
    (convexHull_mono inter_subset_left) (convexHull_mono inter_subset_right))
  rintro p ⟨m,n⟩
  obtain ⟨K,k,r⟩ := g.path m
  obtain ⟨L,l,s⟩ := f.path n
  have eq := Path.unique inj r s
  subst L
  exact convexHull_mono (subset_inter k l) r.contains

theorem Flag.lead (g : Flag D S a b c) (m : x ∈ ({a,b,c} : Set Space)) : down D a x := by
  simp only [mem_insert_iff,mem_singleton_iff] at m
  rcases m with rfl|rfl|rfl
  · exact base
  · exact g.fst.1
  exact g.fst.1.comp g.snd.1

theorem Flag.back (g : Flag D S a b c) (m : x ∈ ({a,b,c} : Set Space)) : down D x c := by
  simp only [mem_insert_iff,mem_singleton_iff] at m
  rcases m with rfl|rfl|rfl
  · exact g.fst.1.comp g.snd.1
  · exact g.snd.1
  exact base

theorem Flag.recover (inj : InjOn (key D) S) (g : Flag D S a b c) (f : Flag D S x y z)
    (m : convexHull ℝ {a,b,c} ⊆ convexHull ℝ {x,y,z}) :
    ({a,b,c} : Set Space) ⊆ {x,y,z} := by
  intro t ht
  have s : t ∈ S := by
    simp only [mem_insert_iff,mem_singleton_iff] at ht
    rcases ht with rfl|rfl|rfl
    · exact g.top
    · exact g.mid
    exact g.bot
  obtain ⟨K,l,p⟩ := f.path (m (subset_convexHull ℝ _ ht))
  rw [Path.unique inj p (.one s)] at l
  exact l (mem_singleton _)

theorem ordered (inj : InjOn (key D) S) (g : Flag D S a b c) (f : Flag D S x y z)
    (m : convexHull ℝ {a,b,c} = convexHull ℝ {x,y,z}) : a = x ∧ b = y ∧ c = z := by
  have u := Flag.recover inj g f m.le
  have v := Flag.recover inj f g m.ge
  have r := inj g.top f.top ((g.lead (v (by simp : x ∈ ({x,y,z} : Set Space)))).anti
    (f.lead (u (by simp : a ∈ ({a,b,c} : Set Space)))))
  have t := inj g.bot f.bot ((f.back (u (by simp : c ∈ ({a,b,c} : Set Space)))).anti
    (g.back (v (by simp : z ∈ ({x,y,z} : Set Space)))))
  subst x; subst z
  have w := u (by simp : b ∈ ({a,b,c} : Set Space))
  simp only [mem_insert_iff,mem_singleton_iff] at w
  rcases w with h|h|h
  · exact (g.fst.2 (congrArg _ h.symm)).elim
  · exact ⟨rfl,h,rfl⟩
  exact (g.snd.2 (congrArg _ h)).elim

end SmallCover.Draft.Stars.Fans
