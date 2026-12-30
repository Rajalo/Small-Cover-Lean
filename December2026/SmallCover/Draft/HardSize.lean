import SmallCover.Draft.HardMap

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Hardness
set_option maxHeartbeats 2200000

open Set Bars Gadgets
variable {P Q : Set Plane} {k m : ℕ}

open Rim

/-- A common bound on the number of lists, number of records,
coordinate magnitudes and denominator. It also bounds the number of
bits up to a fixed polynomial. -/
def small (b : Outline) (n : ℕ) :=
  b.scale.natAbs ≤ n ∧ b.loops.length ≤ n ∧ b.loops.flatten.length ≤ n ∧
  ∀ L ∈ b.loops, ∀ e ∈ L, ∀ v ∈ ({e.1,e.2} : Set Addr),
    v.1.natAbs ≤ n ∧ v.2.natAbs ≤ n

theorem small.mono {b : Outline} {n n' : ℕ} (h : small b n) (g : n ≤ n') : small b n' := by
  obtain ⟨a,c,d,f⟩ := h
  refine ⟨a.trans g,c.trans g,d.trans g,?_⟩
  intro L hl e he v hv
  have t := f _ hl _ he _ hv
  exact ⟨t.1.trans g,t.2.trans g⟩

theorem flatten_bound (B : List (List Rect)) (n : ℕ) (h : ∀ L ∈ B, L.length ≤ n) :
    B.flatten.length ≤ B.length * n := by
  induction B with
  | nil => simp
  | cons a l ih =>
    rw [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm _ n]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun L m => h _ (List.mem_cons_of_mem _ m))

theorem limits {d : Drawing} {C : ℤ} (G : Rim.Grid d.faces C) {n : ℕ}
    (hd : d.denominator.natAbs ≤ n) (hc : C.toNat ≤ n) (z : (nodes d.faces C).card ≤ n)
    (sq : (nodes d.faces C).card^2 ≤ n) : small (pack d G) n := by
  have l : (emit G).length ≤ (nodes d.faces C).card := by
    rw [rings]
    unfold leaders
    exact (Finset.card_filter_le _ _).trans Finset.card_attach.le
  have v (x : Point d.faces C) : x.val.1.natAbs ≤ n ∧ x.val.2.natAbs ≤ n := by
    have b := bounds G ((vertex G).mp x.property)
    omega
  refine ⟨hd,l.trans z,?_,?_⟩
  · refine (flatten_bound (emit G) (nodes d.faces C).card ?_).trans ?_
    · intro L m
      obtain ⟨x,_,rfl⟩ := (emitted G _).mp m
      rw [ring_len]
      exact (closed_walk G x).2.1
    rw [pow_two] at sq
    exact (Nat.mul_le_mul_right _ l).trans sq
  intro L hl e he u hu
  obtain ⟨t,rfl⟩ := (trace_iff G e).mp ⟨L,hl,he⟩
  rcases hu with rfl|h
  · exact v t
  rw [mem_singleton_iff] at h
  exact h.symm ▸ v (cycles G t)

def coord (m k : ℕ) := 8*(120*k+41)^2*((2*(40*k)+22)*(2*m*m))+1
def scaleMax (m k : ℕ) := 8*(8*(120*k+41)^2*(2*m*m)+2)
def sites (m k : ℕ) := (2*(8*coord m k)+1)^2
def sizeMax (m k : ℕ) := scaleMax m k + 8*coord m k + sites m k + (sites m k)^2

theorem coord_eq (m k : ℕ) : coordinateBound m k = (coord m k : ℤ) := by
  unfold coord coordinateBound radiusBound span len
  push_cast
  rfl

theorem scale_eq (m k : ℕ) : 8*denominatorBound m k = (scaleMax m k : ℤ) := by
  unfold denominatorBound len scaleMax
  push_cast
  rfl

variable (s : Mode) (E : List (Fin m × Fin m)) (hk : 2 ≤ k)

theorem nodes_bound : (nodes (drawing s E k).faces (radius m k)).card ≤ sites (max m 4) k := by
  apply node_limit.trans
  unfold radius sites
  rw [coord_eq]
  apply Nat.pow_le_pow_left
  omega

theorem serialization : small (instanceOf s E hk) (sizeMax (max m 4) k) := by
  have ds : (drawing s E k).denominator ≤ (scaleMax (max m 4) k:ℤ) := by
    rw [← scale_eq]
    cases s with
    | connected =>
      have b := scale_limit (k:=k) E
      have c := (wellformed .connected E hk).1
      change (reduceGraph E k).denominator ≤ _
      change 0 < (reduceGraph E k).denominator at c
      omega
    | disco => exact simple_scale_limit E
  have z := nodes_bound (k:=k) s E
  have sq := Nat.pow_le_pow_left z 2
  have pos := (wellformed s E hk).1
  unfold instanceOf
  apply limits
  · unfold sizeMax; omega
  · unfold radius sizeMax
    rw [coord_eq]
    omega
  · unfold sizeMax; omega
  · unfold sizeMax; omega

end SmallCover.Draft.Mesh.Hardness
