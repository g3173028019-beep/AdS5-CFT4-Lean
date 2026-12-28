import AdS5CFT4.Perturbative.TraceCutCertificate
import AdS5CFT4.Perturbative.ThreeMagnonParity

/-! # Exact nonplanar distinction between a planar parity pair

All cut multiplicities are certified before applying any numerical matrices.
For traceless fields the odd L=7 state survives unchanged at full one loop;
the even state produces genuine products of traces. A mixing term need not
by itself determine the entire finite-color spectrum. -/
noncomputable section
namespace AdS5CFT4.Perturbative.ThreeMagnon.Seven
open TraceCut
open scoped BigOperators
set_option linter.unusedSimpArgs false

def Xw : Word := [false]
def Zw : Word := [true]
def XZ : Word := [false,true]
def ZZ : Word := [true,true]
def XZZ : Word := [false,true,true]
def XXXZZ : Word := word3 0 0 2
def XXZXZ : Word := word3 0 1 1
def XXZZZ : Word := BMN.twoWord 0 3
def XZXZZ : Word := BMN.twoWord 1 2
def XZXZ : Word := BMN.twoWord 1 1
def XXZZ : Word := BMN.twoWord 0 2

def A := pack XXXZZ ZZ
def B := pack XXZXZ ZZ
def C := pack XXZZZ XZ
def D := pack XZXZ XZZ
def E := pack XXZZ XZZ
def F := pack XZ XZXZZ

-- Positive terms of the target move to the negative side of the checked
-- permutation; the strong relation compares individual multisets, not hashes.
set_option maxRecDepth 32768 in
theorem cert400 : (pos (word3 4 0 0)++[B,B,D,D,F,F]).Perm (neg (word3 4 0 0)++[A,A,C,C,E,E]) := by decide
set_option maxRecDepth 32768 in
theorem cert310 : (pos (word3 3 1 0)++[A,F]).Perm (neg (word3 3 1 0)++[B,C]) := by decide
set_option maxRecDepth 32768 in
theorem cert301 : (pos (word3 3 0 1)++[A,F]).Perm (neg (word3 3 0 1)++[B,C]) := by decide
set_option maxRecDepth 32768 in
theorem cert220 : (pos (word3 2 2 0)++[D,D,C,C]).Perm (neg (word3 2 2 0)++[E,E,F,F]) := by decide
set_option maxRecDepth 32768 in
theorem cert211 : (pos (word3 2 1 1)++[E,E,E,E,C,C]).Perm (neg (word3 2 1 1)++[D,D,D,D,F,F]) := by decide

variable {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]

def residual : Pol ι R := 10*((obs XXXZZ-obs XXZXZ)*obs ZZ - (obs XXZZZ-obs XZXZZ)*obs XZ)

theorem cut_pair (φ : Pol ι R →+* S) (h : ∀ f : Bool,φ (obs [f])=0) :
    φ (sevenOdd (fun r s t=>nonplanar (word3 r s t)))=0 ∧
    φ (sevenEven (fun r s t=>nonplanar (word3 r s t)))=φ residual := by
  have a := certify φ h _ _ _ cert400
  have b := certify φ h _ _ _ cert310
  have c := certify φ h _ _ _ cert301
  have d := certify φ h _ _ _ cert220
  have e := certify φ h _ _ _ cert211
  simp only [A,B,C,D,E,F,bag,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,actual_pack] at a b c d e
  simp only [sevenOdd,sevenEven,residual,map_sub,map_add,map_mul,map_ofNat,a,b,c,d,e]
  constructor <;> ring

theorem loop_nat (n : ℕ) (p : Pol ι R) : oneLoop ((n:Pol ι R)*p)=(n:Pol ι R)*oneLoop p := by
  induction n with
  | zero => simpa using oneLoop_sub (0:Pol ι R) 0
  | succ n ih => simp [Nat.cast_add_one,add_mul,oneLoop_add,ih]

/-- On every traceless rank-N point (or the whole coordinate quotient),
the odd vector is an exact finite-N eigenvector whenever nonzero. The even
vector carries the explicitly identified residual. -/
theorem full_action (φ : Pol ι R →+* S) (h : ∀ f : Bool,φ (obs [f])=0) :
    φ (oneLoop (sevenOdd three)) = 5*(Fintype.card ι:S)*φ (sevenOdd three) ∧
    φ (oneLoop (sevenEven three)) = 5*(Fintype.card ι:S)*φ (sevenEven three)+φ residual := by
  have G (r s t : ℕ) : oneLoop (three r s t : Pol ι R) =
    (Fintype.card ι : Pol ι R)*planarH (word3 r s t)+nonplanar (word3 r s t) := planar_and_nonplanar _
  obtain ⟨P,Q⟩ := seven_actions (ι:=ι) (R:=R)
  obtain ⟨U,V⟩ := cut_pair φ h
  have P' := congrArg φ P
  have Q' := congrArg φ Q
  simp only [sevenOdd,sevenEven,map_add,map_sub,map_mul,map_natCast,map_ofNat] at P' Q' U V
  simp only [sevenOdd,sevenEven,oneLoop_add,oneLoop_sub,show (2:Pol ι R)=(2:ℕ) by rfl,
    show (3:Pol ι R)=(3:ℕ) by rfl,loop_nat,G,map_add,map_sub,map_mul,map_natCast,map_ofNat]
  constructor
  · linear_combination (Fintype.card ι:S)*P'+U
  · linear_combination (Fintype.card ι:S)*Q'+V

end AdS5CFT4.Perturbative.ThreeMagnon.Seven
#print axioms AdS5CFT4.Perturbative.ThreeMagnon.Seven.full_action
