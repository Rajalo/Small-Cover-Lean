import SmallCover.Draft.PanelSection

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Panels
set_option maxHeartbeats 2200000
set_option maxRecDepth 2600

open Set Grid Stars Stars.Fans

namespace Walk

abbrev Word (m : ℕ) := Fin m → AffineSign
abbrev Test := (m : ℕ) → Word m → Bool
variable (t : Test)

def step {m} (σ : Word m) : List (Word (m+1)) :=
  (Finset.univ.toList.map (fun s : AffineSign => (Fin.snoc σ s : Word (m+1)))).filter (t (m+1))

/-- The reference list specifies the order. -/
def order : (m : ℕ) → List (Word m)
  | 0 => [Fin.elim0]
  | m+1 => (order m).flatMap (step t)

variable {R : Type}
/-- Stream a prefix to the next level as soon as it passes its test.
Only the current prefix path and the consumer's state are retained. -/
def feed : (m : ℕ) → (R → Word m → R) → R → R
  | 0,f,r => f r Fin.elim0
  | m+1,f,r => feed m (fun a σ => (step t σ).foldl f a) r

theorem folds {X Y : Type} (g : X → List Y) (l : List X) (f : R → Y → R) (r : R) :
    (l.flatMap g).foldl f r = l.foldl (fun a σ => (g σ).foldl f a) r := by
  induction l generalizing r with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons,List.foldl_append,ih,List.foldl_cons]

theorem scan (m) (f : R → Word m → R) (r : R) :
    feed t m f r = (order t m).foldl f r := by
  induction m with
  | zero => rfl
  | succ m ih => rw [feed,order,folds,ih]

theorem exact_order (m : ℕ) : (order t m).toFinset = incrementalLabels t m := by
  induction m with
  | zero => simp [order,incrementalLabels]
  | succ m ih =>
    ext σ
    rw [incrementalLabels,← ih,order]
    by_cases g : t (m+1) σ = true <;> simp [step,Finset.mem_biUnion,g]

theorem distinct (m) : (order t m).Nodup := by
  induction m with
  | zero => simp [order]
  | succ m ih =>
    rw [order,List.nodup_flatMap]
    constructor
    · intro σ _
      unfold step
      apply List.Nodup.filter
      refine List.Nodup.map ?_ (Finset.nodup_toList _)
      intro x y e
      simpa using congrFun e (Fin.last m)
    apply List.Pairwise.imp_of_mem _ ih
    intro a b _ _ d v h g
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
    obtain ⟨y,_,e⟩ := List.mem_map.mp (List.mem_filter.mp g).1
    apply d
    funext i
    simpa using congrFun e.symm i.castSucc

/-- Count and remember only the requested item. -/
def mark {X : Type} (j : ℕ) (p : ℕ × Option X) (x : X) :=
  (p.1+1, if p.1 = j then some x else p.2)

theorem seek {X : Type} (l : List X) (i k : ℕ) (a : Option X) :
    l.foldl (mark (i+k)) (i,a) = (i+l.length, l[k]?.or a) := by
  induction l generalizing i k a with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero =>
      have after (j : ℕ) (h : i < j) (L : List X) :
          L.foldl (mark i) (j,some x) = (j+L.length,some x) := by
        induction L generalizing j with
        | nil => simp
        | cons y ys hy =>
          rw [List.foldl_cons,show mark i (j,some x) y = (j+1,some x) by simp [mark,h.ne']]
          rw [hy _ (by omega),List.length_cons]
          congr 1; omega
      rw [List.foldl_cons,Nat.add_zero,show mark i (i,a) x = (i+1,some x) by simp [mark],after _ (by omega)]
      simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    | succ k =>
      rw [List.foldl_cons,show mark (i+k.succ) (i,a) x = (i+1,a) by simp [mark]]
      rw [show i+k.succ = i+1+k by omega,ih]
      simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

end Walk
end SmallCover.Draft.Panels
