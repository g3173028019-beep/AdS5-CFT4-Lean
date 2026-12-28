import AdS5CFT4.Perturbative.TraceWord

/-! # Four-site chiral functions on the literal Konishi color trace

States are the six length-four cyclically marked words with two letters
of each species, not six independent gauge-invariant states. Site swaps
are checked on the underlying letters, and the quotient uses the actual
matrix trace identity. Integer rows are derived from products of P−1,
including the wraparound bond, prior to inserting diagram coefficients. -/
namespace AdS5CFT4.Perturbative.Konishi.Chiral
set_option linter.unusedSimpArgs false

def bitword : Fin 6→Word := ![[false,false,true,true],[false,true,false,true],
  [false,true,true,false],[true,false,false,true],[true,false,true,false],[true,true,false,false]]
def sw : Fin 4→Fin 6→Fin 6 := ![![0,3,4,1,2,5],![1,0,2,3,5,4],![0,2,1,4,3,5],![4,5,2,3,0,1]]
def markedSwap (j : Fin 4) (w : Word) :=
  let h:ℕ:=(j.val+1)%4
  (w.set j.val w[h]!).set h w[j.val]!
theorem literal_bonds : ∀j w,bitword (sw j w)=markedSwap j (bitword w):=by decide

def cascade {V : Type*} [AddCommGroup V] (s : ℕ) : List ℕ→(Fin 6→V)→Fin 6→V
  | [],v,w=>v w
  | j::js,v,w=>cascade s js v (sw ⟨(s+j)%4,Nat.mod_lt _ (by decide)⟩ w)-cascade s js v w
def chi {V : Type*} [AddCommGroup V] (s : List ℕ) (v : Fin 6→V) (w : Fin 6) :=
  cascade 0 s v w+cascade 1 s v w+cascade 2 s v w+cascade 3 s v w
def delta {V : Type*} [AddCommGroup V] (s : List ℕ) (v : Fin 6→V) :=chi s v 1-chi s v 0

theorem natural {V Y : Type*} [AddCommGroup V] [AddCommGroup Y] (L : V→+Y) (r : ℕ)
    (s : List ℕ) (v : Fin 6→V) (w : Fin 6) : L (cascade r s v w)=cascade r s (L∘v) w:=by
  induction s generalizing w with
  | nil=>rfl
  | cons j s ih=>simp only [cascade,map_sub,ih]
theorem natural_delta {V Y : Type*} [AddCommGroup V] [AddCommGroup Y] (L : V→+Y)
    (s : List ℕ) (v : Fin 6→V) : L (delta s v)=delta s (L∘v):=by
  simp only [delta,chi,map_sub,map_add,natural]

def packet : Fin 6→ℤ×ℤ := ![(0,1),(1,0),(0,1),(0,1),(1,0),(0,1)]
def table : List (List ℕ × ℤ) :=
  [([1],-6),([1,2],6),([2,1],6),([1,3],12),([1,2,3],-6),([3,2,1],-6),
   ([1,3,2],-12),([2,1,3],-12),([2,4,1,3],24),([1,4,3,2],6),([4,1,2,3],6),
   ([2,1,3,2],12),([4,1,3,2],12)]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
theorem computed : table.all (fun t=>decide (delta t.1 packet=(t.2,-t.2)))=true:=by decide

def read {V : Type*} [AddCommGroup V] (A B : V) : ℤ×ℤ→+V where
  toFun p:=p.1 • A+p.2 • B
  map_zero' := by simp
  map_add' p q:=by simp only [Prod.fst_add,Prod.snd_add,add_zsmul];abel

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
noncomputable def trWord (k : Fin 6) : Pol ι R:=obs (bitword k)
noncomputable def descendant : Pol ι R:=trWord 1-trWord 0

theorem cyclic_read : trWord (ι:=ι) (R:=R)=read (trWord 1) (trWord 0)∘packet:=by
  funext w;fin_cases w
  · simp [packet,read,Function.comp_def]
  · simp [packet,read,Function.comp_def]
  · change obs [false,true,true,false]= _
    calc
      _ = trWord 0 := (obs_rotate (ι:=ι) (R:=R) [false] [false,true,true]).symm
      _ = _ :=by change trWord 0=(0:ℤ) • trWord 1+(1:ℤ) • trWord 0;simp
  · change obs [true,false,false,true]= _
    calc
      _ = trWord 0 := (obs_rotate (ι:=ι) (R:=R) [false,false,true] [true]).symm
      _ = _ :=by change trWord 0=(0:ℤ) • trWord 1+(1:ℤ) • trWord 0;simp
  · change obs [true,false,true,false]= _
    calc
      _ = trWord 1 := (obs_rotate (ι:=ι) (R:=R) [false] [true,false,true]).symm
      _ = _ :=by change trWord 1=(1:ℤ) • trWord 1+(0:ℤ) • trWord 0;simp
  · change obs [true,true,false,false]= _
    calc
      _ = trWord 0 := (obs_rotate (ι:=ι) (R:=R) [false,false] [true,true]).symm
      _ = _ :=by change trWord 0=(0:ℤ) • trWord 1+(1:ℤ) • trWord 0;simp

theorem measured (s : List ℕ) (m : ℤ) (h : (s,m)∈table) :
    delta s (trWord (ι:=ι) (R:=R))=m • descendant:=by
  have H : delta s packet=(m,-m):=of_decide_eq_true (List.all_eq_true.mp computed (s,m) h)
  calc
    _=read (trWord 1) (trWord 0) (delta s packet):=by rw [natural_delta,←cyclic_read]
    _=_:=by rw [H];simp [read,descendant,smul_sub,sub_eq_add_neg]

end AdS5CFT4.Perturbative.Konishi.Chiral
#print axioms AdS5CFT4.Perturbative.Konishi.Chiral.measured
