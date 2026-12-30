import SmallCover.Draft.ReleaseStream

/-! Charge the axis scans actually invoked by a successor request, including exhausted levels and the first request after a rollover. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

namespace Cursor
open Grid
variable {α β : Type} (f : Option α → Option α) (g : α → Option β → Option β)
    (cf : Option α → ℕ) (cg : α → Option β → ℕ)
def rollover (q : Option α) : ℕ :=
  cf q + match f q with
    | none => 0
    | some x => cg x none
def calls : Option (α ×ₗ β) → ℕ
  | none => rollover f cf cg none
  | some z =>
    let x := (ofLex z).1
    let q := some (ofLex z).2
    cg x q + match g x q with
      | some _ => 0
      | none => rollover f cf cg (some x)
theorem calls_bound {m n} (a : ∀ q, cf q ≤ m) (b : ∀ x q, cg x q ≤ n) (q) :
    calls f g cf cg q ≤ m + 2*n := by
  have r (w) : rollover f cf cg w ≤ m + n := by
    apply Nat.add_le_add (a _)
    split
    · omega
    exact b _ _
  cases q with
  | none => exact (r none).trans (by omega)
  | some z =>
    rw [calls]
    refine le_trans (b := n + (m+n)) (Nat.add_le_add (b _ _) ?_) (by omega)
    split
    · omega
    exact r _

variable (C : Cutter) (D : Surface) (b : ℕ)
def twoWork (x : ℤ) :=
  let l := blades b 0 x
  let S := slab C D b 0 x
  calls (axis b S 1) (fun y => axis b (slab C S b 1 y) 2)
    (fun _ => steps C D l) (fun y _ => steps C D (l ++ blades b 1 y))
def work := calls (axis b D 0) (fun x => two C (slab C D b 0 x) b)
  (fun _ => steps C D []) (twoWork C D b)

theorem work_bound (h : C.ok D) (q) :
    work C D b q ≤ 7 * (rate C * sortCost D.n) := by
  let r := rate C * sortCost D.n
  have s (x t) : twoWork C D b x t ≤ r + 2*r := by
    unfold twoWork
    apply calls_bound
    · intro; exact steps_cost h _ (by simp [blades])
    intro y _
    exact steps_cost h _ (by simp [blades])
  unfold work
  apply le_trans (b := r + 2*(r+2*r))
  · apply calls_bound
    · intro; exact steps_cost h [] (by decide)
    exact s
  change r + 2*(r+2*r) ≤ 7*r
  omega
end Cursor

end SmallCover.Draft.Clip
