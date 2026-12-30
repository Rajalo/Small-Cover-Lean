import SmallCover.Draft.BlockStream

/-! For each stage of the stream there is exactly one integer interval per positive shell. Their finite union, with duplicate indices merged, enumerates precisely the next nonempty slices. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

open Grid Stars Set
variable {M : Set Space} {b : ℕ} {d : Fin 3}

theorem slice_range (hb : 0 < b) {l u : ℝ} (lt : l < u)
    (e : (fun z : Space => z d) '' M = Ioo l u) (k : ℤ) :
    (slice M b d k).Nonempty ↔ k ∈ Finset.Ico ⌊l/(b:ℝ)⌋ ⌈u/(b:ℝ)⌉ := by
  have bp : (0:ℝ) < b := by exact_mod_cast hb
  rw [Finset.mem_Ico,← index_interval (div_lt_div_of_pos_right lt bp)]
  constructor
  · rintro ⟨x,hx,hs⟩
    have a : x d ∈ Ioo l u := e ▸ (show x d ∈ (fun z : Space => z d) '' M from ⟨x,hx,rfl⟩)
    exact ⟨_,⟨div_lt_div_of_pos_right a.1 bp,div_lt_div_of_pos_right a.2 bp⟩,hs⟩
  rintro ⟨t,⟨a,c⟩,h⟩
  have g : t*b ∈ Ioo l u := ⟨(div_lt_iff₀ bp).mp a,(lt_div_iff₀ bp).mp c⟩
  obtain ⟨x,hx,f⟩ := e.symm.subset g
  refine ⟨x,hx,?_⟩
  change x d = t*b at f
  rwa [f,mul_div_cancel_right₀ _ bp.ne']

namespace Collars
variable {S : Type} [Finite S] (F : Collars S)
theorem shell_stream (hb : 0 < b) (d : Fin 3)
    (op : IsOpen M) (w : F.free = M ∪ (closure M)ᶜ) (ex : F.base ∉ M)
    (co : ∀ s, IsCompact (closure (F.inn s))) (positive : S → Prop)
    (sign : ∀ s, positive s ↔ (F.band s ∩ F.inn s ∩ M).Nonempty) :
    ∃ L U : S → Space, (∀ s, L s ∈ frontier (F.inn s) ∧ U s ∈ frontier (F.inn s)) ∧
    ∀ k, (slice M b d k).Nonempty ↔
      ∃ s, positive s ∧ k ∈ Finset.Ico ⌊L s d/(b:ℝ)⌋ ⌈U s d/(b:ℝ)⌉ := by
  have g (s : S) : ∃ x y, x ∈ frontier (F.inn s) ∧ y ∈ frontier (F.inn s) ∧
      x d < y d ∧ (fun z : Space => z d) '' (F.inner s).val = Ioo (x d) (y d) := by
    obtain ⟨x,hx,y,hy,h⟩ := F.outer_projection (co s) d
    exact ⟨x,y,hx,hy,h⟩
  choose L U h using g
  have bij := F.shell_atoms op w ex positive sign
  have t (s) := slice_range hb (h s).2.2.1 (h s).2.2.2
  refine ⟨L,U,fun s => ⟨(h s).1,(h s).2.1⟩,?_⟩
  intro k
  constructor
  · rintro ⟨x,hx,a⟩
    obtain ⟨s,hs,es⟩ := bij.surjOn (show connectedComponentIn M x ∈ rooms M from ⟨x,hx,rfl⟩)
    refine ⟨s,hs,(t s k).mp ⟨x,?_,a⟩⟩
    exact es.symm.subset (mem_connectedComponentIn hx)
  rintro ⟨s,hs,hk⟩
  obtain ⟨x,hx,a⟩ := (t s k).mpr hk
  exact ⟨x,(room_info op ⟨_,bij.mapsTo hs⟩).2.2 hx,a⟩
end Collars

end SmallCover.Draft.Clip
