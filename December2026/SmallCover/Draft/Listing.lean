import SmallCover.Draft.Extent

/-! Executable enumerators. The specification on a listing states
that it emits precisely the requested set of mesh rectangles. Repeated
faces are harmless. No selection operator is used by the enumerator. -/
namespace SmallCover.Draft.Mesh
open Set
set_option maxHeartbeats 1100000

structure Listing (S : Set Rect) where
  data : List Rect
  spec : ∀ e, e ∈ data ↔ e ∈ S

def ints (l r : ℤ) : List ℤ := (List.range (r-l).toNat).map fun (i : ℕ) => l+(i:ℤ)

theorem ints_mem {l r d : ℤ} : d ∈ ints l r ↔ l ≤ d ∧ d < r := by
  simp only [ints,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,h,rfl⟩
    omega
  · rintro ⟨lo,hi⟩
    exact ⟨(d-l).toNat,by omega,by omega⟩

theorem ints_length (l r : ℤ) : (ints l r).length = (r-l).toNat := by simp [ints]

def Listing.one (r : Rect) : Listing {r} :=
  ⟨[r],fun e => by simp⟩

def Listing.add {S T : Set Rect} (u : Listing S) (v : Listing T) : Listing (S ∪ T) :=
  ⟨u.data ++ v.data,fun e => by rw [List.mem_append,u.spec,v.spec,mem_union]⟩

def Listing.all {k : ℕ} {S : Fin k → Set Rect} (u : ∀ i, Listing (S i)) :
    Listing (⋃ i, S i) :=
  ⟨(List.finRange k).flatMap fun i => (u i).data,by
    intro e
    simp only [List.mem_flatMap,List.mem_finRange,true_and,Listing.spec,mem_iUnion]⟩

def listArm (m : ℤ) (a v : Addr) : Listing (arm m a v) :=
  ⟨[core m a,joinH (center m a) v,joinV (center m a) v],fun e => by
    simp only [List.mem_cons,List.not_mem_nil,or_false,arm,bridge,mem_union,
      mem_insert_iff,mem_singleton_iff]⟩

def listPin (m : ℤ) (a v : Addr) : Listing (pin m a v) :=
  (listArm m a v).add (.one _)

def listPath (l r : ℤ) (f : ℤ → Addr) : Listing (pathTiles l r f) :=
  ⟨(ints l r).map fun d => tile (f d),by
    intro e
    simp only [List.mem_map,ints_mem,pathTiles,mem_image,mem_Ico]⟩

def listStrand (m : ℤ) (a b : Addr) (l r : ℤ) (f v : ℤ → Addr) :
    Listing (strand m a b l r f v) :=
  ((listArm m a (v l)).add (listPath l r f)).add (listArm m b (v r))

def listRun (m l r : ℤ) (a : ℤ → Addr) (edge : ℤ → Set Rect)
    (listEdge : ∀ i, Listing (edge i)) : Listing (runMesh m l r a edge) :=
  ⟨core m (a l) :: (ints (l+1) (r+1)).flatMap (fun i => (listEdge i).data),by
    intro e
    simp only [List.mem_cons,List.mem_flatMap,ints_mem,Listing.spec,runMesh,mem_union,
      mem_singleton_iff,mem_iUnion,exists_prop,mem_Ioc]
    apply or_congr_right
    exact exists_congr fun i => and_congr_left (fun _ => by omega)⟩

def listX (m j l r : ℤ) : Listing (alongX m j l r) :=
  listRun m l r (fun n => (n,j)) (fun n => east m n j)
    (fun n => listStrand m (n-1,j) (n,j) (-m) m (hor m n j) (hor m n j))

def listY (m i l r : ℤ) : Listing (alongY m i l r) :=
  listRun m l r (fun n => (i,n)) (fun n => north m i n)
    (fun n => listStrand m (i,n-1) (i,n) (-m) m (ver m i n) (ver m i n))

def listUp (m i j : ℤ) : Listing (rising m i j) :=
  listStrand m (i-1,j-1) (i,j) (-m) m (fun d => pt m (i,j) d d) (fun d => pt m (i,j) d d)
def listDown (m i j : ℤ) : Listing (falling m i j) :=
  listStrand m (i-1,j) (i,j-1) (-m) m (fun d => pt m (i,j) d (-1-d)) (fun d => pt m (i,j) d (-d))

def listGate (m r t : ℤ) : (c : Bool) → Listing (gate m r t c)
  | true => listPin m (r,t-1) (ver m r t 0)
  | false => listPin m (r-1,t) (hor m r t 0)

def listFrame (m l r b t : ℤ) (c : Bool) : Listing (frameMesh m l r b t c) :=
  ((((((((listX m t (l+1) (r-1)).add (listUp m (l+1) t)).add
    (listY m l (b+1) (t-1))).add (listDown m (l+1) (b+1))).add
    (listX m b (l+1) (r-1))).add (listUp m r (b+1))).add
    (listY m r (b+1) (t-1))).add (listDown m r t)).add (listGate m r t c)

end SmallCover.Draft.Mesh
