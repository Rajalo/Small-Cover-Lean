import SmallCover.Draft.LocalRecovery

/-! Worst-case spacing of outputs, including startup and the final drain. An arbitrary order on the previously unreported jobs in the queue suffices. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Grid
set_option maxHeartbeats 2200000

open Finset
variable {J : Type} [DecidableEq J] {n : ℕ}
def visits (v : Fin n → Block) (t : ℕ) := (univ.filter fun i : Fin n => i.val < t).image v
def pending (G : Scans J) (v : Fin n → Block) (S : Finset J) (t : ℕ) :=
  S.filter fun j => ∃ u ∈ visits v t, j ∈ G.incident u
def deadline (n k : ℕ) := min n (27*k)
theorem spacing (n k : ℕ) :
    deadline n 0 = 0 ∧ deadline n k ≤ deadline n (k+1) ∧
      deadline n (k+1) ≤ deadline n k + 27 := by unfold deadline; omega

theorem queued (G : Scans J) (v : Fin n → Block) (inj : Function.Injective v)
    (S : Finset J) (hit : ∀ i, ∃ j ∈ S, j ∈ G.incident (v i)) (t : ℕ) (le : t ≤ n) :
    t ≤ 27 * (pending G v S t).card := by
  let F := visits v t
  have big : t ≤ F.card := by
    let f (i : Fin t) : Fin n := ⟨i.val,lt_of_lt_of_le i.isLt le⟩
    have h : Function.Injective (v ∘ f) := inj.comp fun _ _ g => Fin.ext (congrArg (@Fin.val n) g)
    have sub : univ.image (v ∘ f) ⊆ F := by
      intro u hu
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      exact mem_image.mpr ⟨f i,mem_filter.mpr ⟨mem_univ _,i.isLt⟩,rfl⟩
    simpa only [card_image_of_injective _ h,card_univ,Fintype.card_fin] using card_le_card sub
  let B (j : J) := F.filter fun u => j ∈ G.incident u
  have cover : F ⊆ (pending G v S t).biUnion B := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,s,hj⟩ := hit i
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨s,_,hu,hj⟩,mem_filter.mpr ⟨hu,hj⟩⟩
  refine big.trans (listing _ F B cover ?_).1
  intro j hj
  obtain ⟨u,_,hu⟩ := (mem_filter.mp hj).2
  have s : B j ⊆ zone u 1 := by
    intro a ha
    exact (zone_exact u a 1).mpr (G.near u a j hu (mem_filter.mp ha).2)
  exact (card_le_card s).trans (zone_size u 1)

def issue (Q : ℕ → Finset J) : ℕ → Finset J
  | 0 => ∅
  | k+1 =>
    let E := issue Q k
    match (Q (k+1) \ E).toList.head? with
    | some j => insert j E
    | none => E

theorem issue_step {Q : ℕ → Finset J} {k : ℕ} (h : (issue Q k).card < (Q (k+1)).card) :
    ∃ j ∈ Q (k+1), j ∉ issue Q k ∧ issue Q (k+1) = insert j (issue Q k) := by
  let R := Q (k+1) \ issue Q k
  have hn : R.Nonempty := sdiff_nonempty.mpr (fun s => (not_le_of_gt h) (card_le_card s))
  have hl : R.toList ≠ [] := by simpa [R] using Finset.nonempty_iff_ne_empty.mp hn
  obtain ⟨j,e⟩ := Option.isSome_iff_exists.mp (List.isSome_head?.mpr hl)
  have g := mem_sdiff.mp (mem_toList.mp (List.mem_of_mem_head? e))
  refine ⟨j,g.1,g.2,?_⟩
  rw [issue]
  simp only [R] at e
  rw [e]

theorem output_schedule (G : Scans J) (v : Fin n → Block) (inj : Function.Injective v)
    (S : Finset J) (hit : ∀ i, ∃ j ∈ S, j ∈ G.incident (v i))
    (used : ∀ j ∈ S, ∃ i, j ∈ G.incident (v i)) :
    let Q := fun k => pending G v S (deadline n k)
    issue Q S.card = S ∧ deadline n S.card = n ∧
    ∀ k < S.card, ∃ j ∈ Q (k+1), j ∉ issue Q k ∧ issue Q (k+1) = insert j (issue Q k) := by
  intro Q
  have sub (k) : Q k ⊆ S := filter_subset _ _
  have e : pending G v S n = S := by
    apply filter_true_of_mem
    intro j hj
    obtain ⟨i,g⟩ := used j hj
    exact ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ i,i.isLt⟩),g⟩
  have cap := queued G v inj S hit n le_rfl
  rw [e] at cap
  have supply (k) (hk : k ≤ S.card) : k ≤ (Q k).card := by
    by_cases h : n ≤ 27*k
    · simpa [Q,deadline,min_eq_left h,e] using hk
    have c := queued G v inj S hit (27*k) (by omega)
    simp only [Q,deadline,min_eq_right (by omega : 27*k ≤ n)]
    omega
  have inv (k) (hk : k ≤ S.card) : issue Q k ⊆ S ∧ (issue Q k).card = k := by
    induction k with
    | zero => simp [issue]
    | succ k ih =>
      obtain ⟨hs,hk'⟩ := ih (by omega)
      obtain ⟨j,hj,ne,eq⟩ := issue_step (Q:=Q) (k:=k) (by rw [hk']; exact supply _ hk)
      rw [eq,card_insert_of_not_mem ne]
      exact ⟨insert_subset (sub _ hj) hs,congrArg Nat.succ hk'⟩
  have g := inv _ le_rfl
  refine ⟨eq_of_subset_of_card_le g.1 g.2.ge,min_eq_left cap,?_⟩
  intro k hk
  exact issue_step (by rw [(inv _ hk.le).2]; exact supply _ hk)

end SmallCover.Draft.Grid
