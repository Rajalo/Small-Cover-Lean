import SmallCover.Draft.GapMesh

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars.Transfer
set_option maxHeartbeats 2000000

open Set Grid Events

open Scheme Fans Ray
/-- A rectangular record reserves signed numerator and positive denominator
for each of the nine coordinates, including the padding at a zero coordinate. -/
def packed (s w : ℕ) := 32*(s+1)*(w+1)
def field (B m : ℕ) := sampleBits (recordWidth B m)
def copyTime (r k B n : ℕ) :=
  let m := lengthFor n r k
  let z := totalSize B m
  bitCharge (n+m+2) (64*(k+1)*(m+1)^2) + z + packed z z

theorem polyTime (r k B : ℕ) : ∃ d, ∀ n, copyTime r k B n ≤ (n+2)^d := by
  obtain ⟨e,u⟩ := uniform
  have n := Major.self (id : ℕ → ℕ)
  let c := Major.num (id : ℕ → ℕ)
  have rn := (c r).mul n
  have m : Major id (fun i => lengthFor i r k) := rn.add ((rn.mul (c k)).mul (c 12))
  have z : Major id (fun i => totalSize B (lengthFor i r k)) :=
    (((c B).add m).add (c 2) |>.pow e).mono (fun _ => u _ _)
  have a := ((n.add m).add (c 2)).charge
    (((c 64).mul ((c k).add (c 1))).mul ((m.add (c 1)).pow 2))
  exact (a.add z).add (((c 32).mul (z.add (c 1))).mul (z.add (c 1)))

theorem bounded {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V] [Nonempty E]
    {A : Finset Class} (H : E → Class → V) {e : ℚ} {B r : ℕ} (ok : RangeOK A (e:ℝ))
    (ne : A.Nonempty) (sz : RatBits e B) (p : 0 < r) :
    let n := Fintype.card E
    let m := lengthFor n r A.card
    let out := table H A e r B
    inputHeight out.val.get (field B m) ∧
    out.work + packed out.val.length (field B m) ≤ copyTime r A.card B n := by
  letI : NeZero r := ⟨p.ne'⟩
  intro n m out
  have a := listed_all A (Fin r × E)
  obtain ⟨_,_,t,l,f⟩ := thickening (many r H) a ok ne sz
  have len : (listed A (Fin r × E)).length = m := list_size r A
  rw [len] at t l f
  have ht : out.work ≤ totalSize B m := t.trans (by unfold totalSize;omega)
  have hl : out.val.length ≤ totalSize B m := l.trans (by unfold totalSize;omega)
  have hf : field B m ≤ totalSize B m := Nat.le_add_left _ _
  refine ⟨f,Nat.add_le_add (ht.trans (Nat.le_add_left _ _)) ?_⟩
  change packed out.val.length _ ≤ packed (totalSize B m) (totalSize B m)
  unfold packed;gcongr

theorem rat_width (e : ℚ) : ∃ B, RatBits e B := by
  let B := e.num.natAbs + e.den
  have z : (B:ℤ) ≤ 2^B := by exact_mod_cast (Nat.lt_two_pow_self (n:=B)).le
  refine ⟨B,ratBits_of_num_den e B (le_trans ?_ z) (le_trans ?_ z)⟩
  · rw [← Int.natCast_natAbs]
    exact_mod_cast Nat.le_add_right _ _
  exact_mod_cast Nat.le_add_left _ _

/-- Uniform metric reduction. The decoder only divides the answer count by
the replication constant. The algorithm receives the one triangulated mesh. -/
theorem below_threshold {e : ℚ} (hp : (0:ℝ) < e) (he : (e:ℝ) ≤ 1/16)
    {α : ℝ} (gap : α < threshold (countAxis (e:ℝ)^3)) :
    let A := colors (e:ℝ)
    4 ≤ A.card ∧ A.card = countAxis (e:ℝ)^3 ∧
    ∃ (β : ℝ) (r B d : ℕ), α < β ∧ β < threshold A.card ∧ 0 < r ∧
      ∀ {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V] [Nonempty E]
        (H : E → Class → V),
        let n := Fintype.card E
        let w := field B (lengthFor n r A.card)
        let out := table H A e r B
        let P := solid H A e r
        Domain out.val P ∧ inputHeight out.val.get w ∧
        out.work + packed out.val.length w ≤ copyTime r A.card B n ∧
        copyTime r A.card B n ≤ (n+2)^d ∧
        ∀ q, target α e P q → source β H A (q/r) := by
  intro A
  obtain ⟨ok,ne,k,g⟩ := valid_colors hp he
  have gap' : α < threshold A.card := by unfold A;rw [k];exact gap
  obtain ⟨β,u,v⟩ := exists_between gap'
  obtain ⟨r,p,z⟩ := amplify_count u A.card
  obtain ⟨B,s⟩ := rat_width e
  obtain ⟨d,h⟩ := polyTime r A.card B
  refine ⟨g,k,β,r,B,d,u,v,p,?_⟩
  intro E V _ _ _ _ H n w out P
  obtain ⟨hw,ht⟩ := bounded H ok ne s p
  exact ⟨valid H ok ne s p,hw,ht,h n,value_transfer H ok ne p z⟩

end SmallCover.Draft.Stars.Transfer

