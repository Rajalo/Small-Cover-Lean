import SmallCover.Draft.IncidencePorts
import SmallCover.Draft.IncidenceWalk

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Logic.Stretch
set_option maxHeartbeats 2000000

open Density Exchange Finset Ray
variable {C : Type} [DecidableEq C] {N : Set (Finset C)} {d b r n : ℕ}

namespace Model
omit [DecidableEq C]
section
variable {V E : Type} [DecidableEq V] (H : Model (Arc N d) V E r)

abbrev Core := {v : V // candidate (H.branch v)}
abbrev Edge := {e : E // candidate (H.branch (H.src e)) ∧ candidate (H.branch (H.dst e))}
def left (e : H.Edge) : H.Core := ⟨_,e.property.1⟩
def right (e : H.Edge) : H.Core := ⟨_,e.property.2⟩
def name (v : H.Core) : C := v.property.choose
theorem named (v : H.Core) : H.branch v.val = item (H.name v) := v.property.choose_spec
def zone (v : H.Core) (x : C) :=
  item x = H.branch v.val ∨ ∃ e, H.src e = v.val ∧ item x ∈ H.mid e

theorem own (v : H.Core) : H.zone v (H.name v) := Or.inl (H.named v).symm

theorem unique_owner {x} {v w : H.Core} (a : H.zone v x) (b : H.zone w x) : v = w := by
  apply Subtype.ext
  rcases a with l|⟨e,h,m⟩ <;> rcases b with t|⟨f,k,u⟩
  · exact H.inj (l.symm.trans t)
  · exact (H.off f _ (l ▸ u)).elim
  · exact (H.off e _ (t ▸ m)).elim
  by_cases g : e=f
  · subst f;exact h.symm.trans k
  exact (Set.disjoint_left.mp (H.privateAt e f g) m u).elim

theorem diff (e : H.Edge) : H.left e ≠ H.right e :=
  fun h => H.distinct e.val (congrArg Subtype.val h)

theorem diff_name (e : H.Edge) : H.name (H.left e) ≠ H.name (H.right e) := by
  intro h
  exact H.diff e (H.unique_owner (H.own _) (h.symm ▸ H.own (H.right e)))

theorem direct [Fintype C] (e : H.Edge) :
    ∃ x ∈ ball N (H.zone (H.left e)) (H.name (H.left e)) (2*r+1),
      ∃ F ∈ N, x ∈ F ∧ H.name (H.right e) ∈ F := by
  obtain ⟨n,h,p⟩ := H.path e.val
  change Route _ (insert (H.branch (H.left e).val) _) (H.branch (H.left e).val)
    (H.branch (H.right e).val) n at p
  rw [H.named,H.named] at p
  apply projected (H.own (H.left e)) _ p h (H.diff_name e)
  rintro z (k|k)
  · exact Or.inl (k.trans (H.named _).symm)
  exact Or.inr ⟨_,rfl,k⟩

end
variable {V E : Type} [DecidableEq V] (H : Model (Arc N d) V E r)
def minor [Fintype C] : Shallow N H.Core H.Edge (2*r+1) where
  sets v := ball N (H.zone v) (H.name v) (2*r+1)
  center := H.name
  src := H.left
  dst := H.right
  apart _ _ n := disjoint_left.mpr fun _ a b => n (H.unique_owner (inside a) (inside b))
  radius v := radius (H.own v)
  distinct := H.diff
  simple := by
    intro e f h
    apply Subtype.ext
    apply H.simple
    have z := congrArg (Finset.image (Subtype.val : H.Core → V)) h
    simpa [left,right] using z
  touch := by
    intro e
    obtain ⟨x,h,b⟩ := H.direct e
    exact ⟨x,h,_,ball_iff.mpr ⟨0,Nat.zero_le _,.start (H.own _)⟩,b⟩

end Model
end SmallCover.Draft.Logic.Stretch
