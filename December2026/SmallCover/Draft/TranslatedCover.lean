import SmallCover.Draft.TranslationEvents

/-! Transfer both kinds of cover by the labels of the selected components. The same stored record works throughout an entire parameter face. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Reuse.Template
set_option maxHeartbeats 2200000

open Grid Exchange CellSystem
variable {J I : Type} [Fintype J] [DecidableEq J] (T : Template J)
abbrev Label (J : Type) := J → AffineSign
def cut (u : Param) (D : Label J → Prop) : Set XY :=
  {x | D (fun j => affineSign (affineValue (T.planes j) (T.offset u j) x))}
abbrev Tag (p : Param) := RealizedAffineCell T.planes (T.offset p)
def record {p : Param} (D : Label J → Prop) (i : T.Tag p) :=
  closure (connectedComponentIn (T.cut p D) ((affineCellSystem T.planes (T.offset p)).base i))
def replay {p q : Param} (e : T.key p = T.key q) (D : Label J → Prop) (i : T.Tag p) :=
  closure (connectedComponentIn (T.cut q D)
    ((matchedAffineCellSystem T.planes (T.offset p) T.planes (T.offset q) (T.same_labels e)).base i))

theorem reuse_connected {p q : Param} (e : T.key p = T.key q)
    (D : Label J → Prop) (U : I → Label J → Prop) (tag : I → T.Tag p) (S : Finset I) :
    Covers (fun i x => x ∈ T.record (U i) (tag i)) (closure (T.cut p D)) S ↔
    Covers (fun i x => x ∈ T.replay e (U i) (tag i)) (closure (T.cut q D)) S := by
  have inc := affineCellSystem_sameIncidence _ _ _ _ (T.same_labels e)
  have matched := affineCellSystem_matched_predicate _ _ _ _ (T.same_labels e)
  exact matched_covers_iff _ _ _ _ ((matched D).closure inc)
    (fun i => T.record (U i) (tag i)) (fun i => T.replay e (U i) (tag i))
    (fun i => (matched (U i)).component_closure inc (tag i)) S

theorem reuse_disconnected {p q : Param} (e : T.key p = T.key q)
    (D : Label J → Prop) (U : I → Label J → Prop) (S : Finset I) :
    Covers (fun i x => x ∈ closure (T.cut p (U i))) (closure (T.cut p D)) S ↔
    Covers (fun i x => x ∈ closure (T.cut q (U i))) (closure (T.cut q D)) S := by
  have inc := affineCellSystem_sameIncidence _ _ _ _ (T.same_labels e)
  have matched := affineCellSystem_matched_predicate _ _ _ _ (T.same_labels e)
  exact matched_covers_iff _ _ _ _ ((matched D).closure inc)
    (fun i => closure (T.cut p (U i))) (fun i => closure (T.cut q (U i)))
    (fun i => (matched (U i)).closure inc) S

theorem replay_at {p q : Param} (e : T.key p = T.key q) (D : Label J → Prop)
    (i : T.Tag p) {x : XY} (hx : x ∈ affineCell T.planes (T.offset q) i.val)
    (valid : D i.val) :
    x ∈ T.cut q D ∧ T.replay e D i = closure (connectedComponentIn (T.cut q D) x) := by
  let E := matchedAffineCellSystem T.planes (T.offset p) T.planes (T.offset q) (T.same_labels e)
  have sub : E.region i ⊆ T.cut q D := by
    intro y hy
    have h : (fun j => affineSign (affineValue (T.planes j) (T.offset q j) y)) = i.val :=
      funext fun j => (AffineSign.holds_iff _ _).mp (hy j)
    change D (fun j => affineSign (affineValue (T.planes j) (T.offset q j) y))
    rwa [h]
  have g := (E.preconnected i).subset_connectedComponentIn (E.base_mem i) sub hx
  exact ⟨sub hx,congrArg closure (connectedComponentIn_eq g)⟩

end SmallCover.Draft.Reuse.Template
