import SmallCover.Draft.FanCells

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars.Fans
set_option maxHeartbeats 2000000

open Set Grid Events
variable {J : Type} {D : Atlas J} {a b c d x y z : Space}

theorem triangular (h : drop D a b) (g : drop D b c) (u : drop D c d)
    (w : drop D d x) : False := by
  obtain ⟨i,m,n⟩ := h.cut
  obtain ⟨j,p,q⟩ := g.cut
  obtain ⟨k,r,s⟩ := u.cut
  obtain ⟨l,t,v⟩ := w.cut
  let f : Fin 4 → Space := ![a-x,b-x,c-x,d-x]
  have lin : LinearIndependent ℝ f := by
    apply Fintype.linearIndependent_iff.mpr
    intro z e
    have equation (o : J) (ex : val D x o = 0) :
        z 0 * val D a o + (z 1 * val D b o + (z 2 * val D c o + z 3 * val D d o)) = 0 := by
      have eq := congrArg (D.f o) e
      simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
        map_add,map_smul,smul_eq_mul,map_zero,f,Matrix.cons_val_zero,Matrix.cons_val_succ] at eq
      have aux (y : Space) : D.f o (y-x) = val D y o := by
        unfold val affineValue at ex ⊢; rw [map_sub];linarith
      simp only [aux] at eq
      exact eq
    have e0 : z 0 = 0 := by
      have hh := equation i (w.1.zero i (u.1.zero i (g.1.zero i n)))
      simpa only [n,g.1.zero i n,u.1.zero i (g.1.zero i n),mul_zero,add_zero,
        mul_eq_zero,m,or_false] using hh
    have e1 : z 1 = 0 := by
      have hh := equation j (w.1.zero j (u.1.zero j q))
      simpa [e0,q,u.1.zero j q,p] using hh
    have e2 : z 2 = 0 := by
      have hh := equation k (w.1.zero k s)
      simpa [e0,e1,s,r] using hh
    have e3 : z 3 = 0 := by simpa [e0,e1,e2,t] using equation l v
    intro idx
    fin_cases idx <;> assumption
  have a' := lin.fintype_card_le_finrank
  simp [Space,Pt,Module.finrank_pi] at a'

theorem final_level [Finite J] {P : Set Space} (h : marked D P) (cl : IsClosed P)
    (m : a ∈ frontier P) (u : drop D a b) (v : drop D b c) (w : down D c d) :
    key D c = key D d := by
  obtain ⟨ha,z,hz,g⟩ := (h.rim cl).mp m
  exact by_contradiction fun ne =>
    triangular ⟨g,fun e => hz ((h z a e).mpr ha)⟩ u v ⟨w,ne⟩

theorem separated (h : drop D a b) (g : drop D b c)
    {s t : ℝ} (w : s • (a-c) = t • (b-c)) : s = 0 ∧ t = 0 := by
  obtain ⟨i,m,n⟩ := h.cut
  have e := g.1.zero i n
  have eq := congrArg (D.f i) w
  have s0 : s = 0 := by
    simp only [map_smul,map_sub,smul_eq_mul] at eq
    unfold val affineValue at m n e
    rw [show D.f i b = D.f i c by linarith, sub_self,mul_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_right (by intro z;apply m;linarith)
  rw [s0,zero_smul] at w
  exact ⟨s0,(smul_eq_zero.mp w.symm).resolve_right (sub_ne_zero.mpr
    (fun eq => g.2 (congrArg _ eq)))⟩
end SmallCover.Draft.Stars.Fans
