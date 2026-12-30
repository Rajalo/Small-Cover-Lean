import SmallCover.Draft.SimpleDomain

/-! An executable normalization of a list of bars by insertion. When an
interval meets the incoming bar in its column, merge and continue. The
merging rule preserves separation from all earlier disjoint intervals. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Bars
open Set Filter Topology
set_option maxHeartbeats 1800000


variable {A : Type} {a b c : Bar} {L : List Bar}

def entries (L : List A) := {v | v ∈ L}
theorem head_entries (x : A) (L : List A) : entries (x::L) = insert x (entries L) := by
  ext; simp [entries]

theorem entries_empty : entries ([] : List A) = ∅ := by ext; simp [entries]

def meet (a b : Bar) := a.col = b.col ∧ overlap a b ∧ a.bot ≤ a.top ∧ b.bot ≤ b.top
instance (x y : Bar) : Decidable (meet x y) := by unfold meet overlap; infer_instance

def put (a : Bar) : List Bar → List Bar
  | [] => [a]
  | b::L => if meet a b then put (merge a b) L else b :: put a L

def normalize : List Bar → List Bar
  | [] => []
  | a::L => put a (normalize L)

theorem put_size (a : Bar) (L : List Bar) : (put a L).length ≤ L.length + 1 := by
  induction L generalizing a with
  | nil => simp [put]
  | cons b L ih =>
    rw [put]
    split
    · exact (ih _).trans (by simp)
    · simp only [List.length_cons]; exact Nat.succ_le_succ (ih _)

theorem normalize_size (L : List Bar) : (normalize L).length ≤ L.length := by
  induction L with
  | nil => exact le_rfl
  | cons a L ih => exact (put_size _ _).trans (Nat.succ_le_succ ih)

theorem put_all (P : Bar → Prop) (keep : ∀ x y, meet x y → P x → P y → P (merge x y))
    (ha : P a) (h : ∀ b ∈ L, P b) : ∀ b ∈ put a L, P b := by
  induction L generalizing a with
  | nil => simpa [put]
  | cons b L ih =>
    have v := h b (by simp)
    have t := fun z hz => h z (List.mem_cons_of_mem b hz)
    rw [put]
    split
    · rename_i e; exact ih (keep _ _ e ha v) t
    · simpa only [List.forall_mem_cons] using And.intro v (ih ha t)

theorem normalize_all (P : Bar → Prop)
    (keep : ∀ x y, meet x y → P x → P y → P (merge x y))
    (h : ∀ b ∈ L, P b) : ∀ b ∈ normalize L, P b := by
  induction L with
  | nil => simp [normalize]
  | cons b L ih => exact put_all P keep (h b (by simp)) (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))

theorem preserve_gap (h : ¬meet c a) (t : ∀ b ∈ L, ¬meet c b) :
    ∀ b ∈ put a L, ¬meet c b := by
  apply put_all (fun z => ¬meet c z) _ h t
  intro x y
  simp only [meet,overlap,merge,min_def,max_def]
  split_ifs <;> omega

theorem meet_swap (h : meet a b) : meet b a := ⟨h.1.symm,⟨h.2.1.2,h.2.1.1⟩,h.2.2.2,h.2.2.1⟩

theorem put_disjoint (a : Bar) (h : L.Pairwise (fun x y => ¬ meet x y)) :
    (put a L).Pairwise (fun x y => ¬meet x y) := by
  induction L generalizing a with
  | nil => simp [put]
  | cons b L ih =>
    obtain ⟨g,p⟩ := List.pairwise_cons.mp h
    rw [put]
    split
    · exact ih _ p
    · rename_i e
      exact List.pairwise_cons.mpr ⟨preserve_gap (fun w => e (meet_swap w)) g,ih _ p⟩

theorem normalized_pairs (L : List Bar) : (normalize L).Pairwise (fun x y => ¬meet x y) := by
  induction L with
  | nil => simp [normalize]
  | cons a _ ih => exact put_disjoint a ih

theorem pairs_equal (p : L.Pairwise (fun x y => ¬meet x y)) (x : a ∈ L) (y : b ∈ L)
    (e : meet a b) : a = b := by
  induction L with
  | nil => contradiction
  | cons z L ih =>
    obtain ⟨g,h⟩ := List.pairwise_cons.mp p
    rcases List.mem_cons.mp x with ax|ax <;> rcases List.mem_cons.mp y with by'|by'
    · exact ax.trans by'.symm
    · subst a; exact False.elim (g _ by' e)
    · subst b; exact False.elim (g _ ax (meet_swap e))
    · exact ih h ax by'

end SmallCover.Draft.Mesh.Bars


