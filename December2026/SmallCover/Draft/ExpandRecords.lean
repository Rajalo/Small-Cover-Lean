import SmallCover.Draft.OutputTickets
import SmallCover.Draft.TileFrame
import SmallCover.Draft.ShiftPricing

/-! From the purchased shift to a list of physical (tile, local identifier) pairs. List order is immaterial. The exact count includes repetitions, and each rank requires a bounded sequence of counter queries. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Scheme
set_option maxHeartbeats 2200000

open Set Grid Ray Logic Exchange Planar Reuse Lattice
open Reuse.Template
variable {n B M q : ℕ} {E : Fin n → Edge} {W : Type} (F : Counter)

def startKey (n M q : ℕ) : Seed n M q :=
  Sum.inl (Sum.inl (.inr (0,⟨0,by simp [DistrictData.cuts]; positivity⟩),false))

abbrev Records (n M q : ℕ) (W : Type) := Word n M q → Finset W
abbrev model (E : Fin n → Edge) (B q : ℕ) (s : Shift M) := shiftModel E (offset s) B M q
def fee (E : Fin n → Edge) (B q : ℕ) (s : Shift M) (R : Records n M q W) :=
  total (model E B q s) F (frame B M) (startKey n M q) R
def loadRow (E : Fin n → Edge) (B q : ℕ) (s : Shift M) (R : Records n M q W) (t : Tile) :=
  R ((model E B q s).index (encode (frame B M) t))

def expand (E : Fin n → Edge) (B q : ℕ) (s : Shift M) (R : Records n M q W) : List (At W) :=
  let H := frame B M
  let T := model E B q s
  (requests T F H (startKey n M q) R).toList.map fun j => ⟨decode (pointAt T F H j),j.2.1⟩

theorem fee_exact (E : Fin n → Edge) (B q : ℕ) (s : Shift M) (R : Records n M q W) :
    fee F E B q s R = ∑ t ∈ frameTiles (frame B M), (loadRow E B q s R t).card :=
  ((model E B q s).price_live F _ (startKey n M q) (fun k => (R k).card)).trans
    (frame_sum (frame_positive B M) _)

theorem expand_eq (E : Fin n → Edge) (B q : ℕ) (s : Shift M) (R : Records n M q W) :
    let L := expand F E B q s R
    L.length = fee F E B q s R ∧ L.toFinset =
      printed (frameTiles (frame B M)) (loadRow E B q s R) ∧ L.Nodup := by
  intro L
  let H := frame B M
  let T := model E B q s
  let a := startKey n M q
  have len : L.length = fee F E B q s R := by
    rw [show L = expand _ _ _ _ _ _ from rfl,expand,List.length_map,Finset.length_toList,requests_card]
    rfl
  have e : L.toFinset = printed (frameTiles H) (loadRow E B q s R) := by
    ext j
    rcases j with ⟨t,w⟩
    rw [List.mem_toFinset,printed,Finset.mem_sigma,frame_mem (frame_positive B M)]
    change _ ↔ encode H t ∈ origins H ∧ w ∈ R (T.index (encode H t))
    rw [← ticket_job T F H a R]
    unfold L expand
    rw [List.mem_map]
    constructor
    · rintro ⟨j,h,b⟩
      have h₁ : decode (pointAt T F H j) = t := congrArg Sigma.fst b
      have h₂ : j.2.1 = w := congrArg (fun j : At W => j.2) b
      refine ⟨j,Finset.mem_toList.mp h,?_,h₂⟩
      rw [← h₁,encode_decode (frame_positive B M) (ticket_ok T F H j).1]
    rintro ⟨j,h,u,v⟩
    refine ⟨j,Finset.mem_toList.mpr h,?_⟩
    change (⟨decode (pointAt T F H j),j.2.1⟩ : At W) = _
    rw [u,v]; rfl
  have h : L.toFinset.card = L.length := by rw [e,printed_card,len,fee_exact]
  exact ⟨len,e,(Multiset.toFinset_card_eq_card_iff_nodup (m:=(L:Multiset (At W)))).mp h⟩

def blockSize (j L K : ℕ) := keyCap j+4*(L+2)+K+1
def compareTime (M j L K : ℕ) := bitCharge (blockSize j L K) (8*(M^2+1))
def wholeTime (F : Counter) (n B M q K U : ℕ) :=
  let j := linesSize n M q
  let L := B+M+2
  M^2*shiftTime F j L (eventWidth B M q) K U + compareTime M j L K

def recordCost (F : Counter) (E : Fin n → Edge) (B q K : ℕ) (s : Shift M) (solve : Word n M q → ℕ) :=
  (model E B q s).charge F (frame B M) (B+M+2) (eventWidth B M q) K (startKey n M q) solve

def costAll (F : Counter) (E : Fin n → Edge) (B q K : ℕ) (solve : Shift M → Word n M q → ℕ) :=
  ((shifts M).map (fun s => recordCost F E B q K s (solve s))).sum +
    compareTime M (linesSize n M q) (B+M+2) K

theorem charge_all {K U : ℕ} (solve : Shift M → Word n M q → ℕ)
    (g : ∀ s, recordCost F E B q K s (solve s) ≤
      shiftTime F (linesSize n M q) (B+M+2) (eventWidth B M q) K U) :
    costAll F E B q K solve ≤ wholeTime F n B M q K U := by
  apply Nat.add_le_add _ le_rfl
  rw [← shifts_length M]
  exact map_sum_cap _ _ _ fun s _ => g s

end SmallCover.Draft.Scheme
