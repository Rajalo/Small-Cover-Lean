import SmallCover.Draft.IncidenceChain

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Logic.Stretch
set_option maxHeartbeats 2000000

open Density Exchange Finset Ray
variable {C : Type} [DecidableEq C] {N : Set (Finset C)} {d b r n : ℕ}

variable {s t : ℕ} {D : Domains (Vars s t) C} {A : Finset C}
omit [DecidableEq C] in
theorem chosen {x : C} : (paint N d A D).chosen (item x) ↔ x ∈ A := by
  constructor
  · rintro ⟨y,m,h⟩
    exact (inj_item h).symm ▸ m
  exact fun m => ⟨_,m,rfl⟩

theorem translated (rank : rankAtMost N d) :
    sentence (Arc N d) (paint N d A D) d ↔
      satisfy (fun e => eval (database N) A e (query d s t)) D := by
  constructor
  · rintro ⟨f,p,a,b,k,l,v⟩
    have get (i) : ∃ x, D i x ∧ f i = item x := (p i).2
    choose e r u using get
    refine ⟨e,(query_correct A rank _).mpr ⟨?_,?_,?_,?_,?_⟩,r⟩
    · intro i j h
      apply a
      rw [Function.comp_apply,Function.comp_apply,u,u]
      exact congrArg item h
    · intro i j h
      apply b
      rw [Function.comp_apply,Function.comp_apply,u,u]
      exact congrArg item h
    · intro x m
      obtain ⟨i,rfl⟩ := mem_entries.mp m
      have p := k i
      rw [u] at p
      exact chosen.mp p
    · apply disjoint_left.mpr
      intro x m h
      obtain ⟨i,rfl⟩ := mem_entries.mp m
      apply l i
      rw [u]
      exact chosen.mpr h
    intro F m
    obtain ⟨w,⟨x,rfl⟩,c,h⟩ := v (demand ⟨F,m⟩) ⟨_,rfl⟩
    refine ⟨x,incident_iff.mp c,?_⟩
    rcases h with ⟨i,j⟩|⟨z,no⟩
    · exact Or.inl (mem_entries.mpr ⟨i,inj_item ((u _).symm.trans j)⟩)
    refine Or.inr ⟨chosen.mp z,fun t => ?_⟩
    obtain ⟨i,rfl⟩ := mem_entries.mp t
    exact no ⟨i,u _⟩
  rintro ⟨e,f,g⟩
  obtain ⟨a,b,h,k,v⟩ := (query_correct A rank e).mp f
  refine ⟨item ∘ e,fun i => ⟨⟨_,rfl⟩,_,g i,rfl⟩,inj_item.comp a,inj_item.comp b,
    fun i => chosen.mpr (h (mem_entries.mpr ⟨i,rfl⟩)),
    fun i z => disjoint_left.mp k (mem_entries.mpr ⟨i,rfl⟩) (chosen.mp z),?_⟩
  rintro w ⟨F,rfl⟩
  obtain ⟨x,m,u⟩ := v _ F.property
  refine ⟨item x,⟨_,rfl⟩,incident_iff.mpr m,?_⟩
  rcases u with z|⟨j,r⟩
  · obtain ⟨i,rfl⟩ := mem_entries.mp z
    exact Or.inl ⟨i,rfl⟩
  refine Or.inr ⟨chosen.mpr j,?_⟩
  rintro ⟨i,t⟩
  exact r (mem_entries.mpr ⟨i,inj_item t⟩)

end SmallCover.Draft.Logic.Stretch

