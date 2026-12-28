import AdS5CFT4.SUSY.DoubleQParity
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
/-! Genuine arbitrary finite tensor product of physical free
singleton letters, not a trace character or assumed
noninteracting spectrum. The actual parity prefix is the
Koszul sign of a local odd supercharge at position j.
PiTensorProduct.map provides the literal multilinear maps;
their sign when inserted at two different slots is derived
using its map_update_smul, not postulated. -/
noncomputable section
open scoped TensorProduct
namespace AdS5CFT4.SUSY.Singleton.IndexDifferential
open Matrix BigOperators Function
abbrev WordFock(n:ℕ):=⨂[ℂ] (_:Fin n),Fock
abbrev WordOcc(n:ℕ):=Fin n→Occupation
instance wordAddCommGroup(n:ℕ):AddCommGroup (WordFock n):=Module.addCommMonoidToAddCommGroup ℂ
abbrev WOp(n:ℕ):=Module.End ℂ (WordFock n)
def wordBasis(n:ℕ):Module.Basis (WordOcc n) ℂ (WordFock n):=
 _root_.Basis.piTensorProduct (fun _:Fin n=>basis)
lemma wordBasis_read(n:ℕ)(p:WordOcc n):wordBasis n p=PiTensorProduct.tprod ℂ (fun i=>basis (p i)):=by
 simp [wordBasis]

def slotFamily{n:ℕ}(j:Fin n)(A:Op):Fin n→Op:=Function.update (fun _=>1) j A
def prefixFamily{n:ℕ}(j:Fin n)(A:Op)(i:Fin n):Op:=if i<j then parityOp else if i=j then A else 1
def site{n:ℕ}(j:Fin n)(A:Op):WOp n:=PiTensorProduct.map (slotFamily j A)
def oddSite{n:ℕ}(j:Fin n)(A:Op):WOp n:=PiTensorProduct.map (prefixFamily j A)
def wordOdd(n:ℕ)(A:Op):WOp n:=∑j:Fin n,oddSite j A
def wordEven(n:ℕ)(A:Op):WOp n:=∑j:Fin n,site j A
def wordQ(n:ℕ):WOp n:=wordOdd n qOp
def wordS(n:ℕ):WOp n:=wordOdd n sOp
def wordH(n:ℕ):WOp n:=wordEven n hOp

lemma site_add{n:ℕ}(j:Fin n)(A B:Op):site j (A+B)=site j A+site j B:=
 PiTensorProduct.map_update_add (fun _:Fin n=>(1:Op)) j A B
lemma site_zero{n:ℕ}(j:Fin n):site j 0=0:=by
 unfold site slotFamily
 rw [←zero_smul ℂ (1:Op),PiTensorProduct.map_update_smul,zero_smul]
lemma map_neg_at{n:ℕ}(j:Fin n)(f:Fin n→Op):
 PiTensorProduct.map (Function.update f j (-(f j)))=
   -(PiTensorProduct.map f:WOp n):=by
 rw [←neg_one_smul ℂ (f j),PiTensorProduct.map_update_smul,Function.update_eq_self]
 exact neg_one_smul ℂ (PiTensorProduct.map f:WOp n)

lemma siteFamily_here{n:ℕ}(j:Fin n)(A:Op):slotFamily j A j=A:=by simp [slotFamily]
lemma siteFamily_else{n:ℕ}(i j:Fin n)(A:Op)(h:i≠j):slotFamily j A i=1:=by simp [slotFamily,h]
lemma oddFamily_here{n:ℕ}(j:Fin n)(A:Op):prefixFamily j A j=A:=by simp [prefixFamily]
lemma oddFamily_before{n:ℕ}(i j:Fin n)(A:Op)(h:i < j):prefixFamily j A i=parityOp:=by simp [prefixFamily,h]
lemma oddFamily_after{n:ℕ}(i j:Fin n)(A:Op)(h:j < i):prefixFamily j A i=1:=by
 simp [prefixFamily,not_lt_of_ge h.le,Ne.symm h.ne]

theorem actual_same_slot{n:ℕ}(j:Fin n)(A B:Op):
 oddSite j A*oddSite j B=site j (A*B):=by
 unfold oddSite site
 rw [←PiTensorProduct.map_mul]
 apply congrArg PiTensorProduct.map
 funext i
 rcases lt_trichotomy i j with h|h|h
 · simp [oddFamily_before i j A h,oddFamily_before i j B h,siteFamily_else i j (A*B) h.ne,parity_square]
 · subst i;simp [oddFamily_here,siteFamily_here]
 · simp [oddFamily_after i j A h,oddFamily_after i j B h,siteFamily_else i j (A*B) (Ne.symm h.ne)]

theorem actual_distinct_slot_lt{n:ℕ}(i j:Fin n)(h:i < j)(A B:Op)
 (oddA:parityOp*A= -(A*parityOp)):
 oddSite i A*oddSite j B= -(oddSite j B*oddSite i A):=by
 unfold oddSite
 rw [←PiTensorProduct.map_mul,←PiTensorProduct.map_mul,←map_neg_at i]
 apply congrArg PiTensorProduct.map
 funext k
 by_cases hi:k=i
 · subst k
   simp only [Function.update_self,oddFamily_here,oddFamily_before _ _ _ h]
   apply LinearMap.ext
   intro v
   have E:=LinearMap.congr_fun oddA v
   change parityOp (A v)= -(A (parityOp v)) at E
   change A (parityOp v)= -(parityOp (A v))
   rw [E,neg_neg]
 · rw [Function.update_of_ne hi]
   by_cases hj:k=j
   · subst k
     simp [oddFamily_after _ _ _ h,oddFamily_here]
   · by_cases H:k < i
     · have J:k < j:=lt_trans H h
       simp [oddFamily_before _ _ _ H,oddFamily_before _ _ _ J]
     · have H':i < k:=lt_of_le_of_ne (le_of_not_gt H) (Ne.symm hi)
       by_cases J:k < j
       · simp [oddFamily_before _ _ _ J,oddFamily_after _ _ _ H']
       · have J':j < k:=lt_of_le_of_ne (le_of_not_gt J) (Ne.symm hj)
         simp [oddFamily_after _ _ _ J',oddFamily_after _ _ _ H']

theorem actual_distinct_slot{n:ℕ}(i j:Fin n)(ne:i≠j)(A B:Op)
 (oddA:parityOp*A= -(A*parityOp))(oddB:parityOp*B= -(B*parityOp)):
 oddSite i A*oddSite j B= -(oddSite j B*oddSite i A):=by
 rcases lt_or_gt_of_ne ne with h|h
 · exact actual_distinct_slot_lt i j h A B oddA
 · rw [actual_distinct_slot_lt j i h B A oddB,neg_neg]

theorem actual_slot_comm{n:ℕ}(i j:Fin n)(A B:Op)
 (hA:A*B=B*A)(hP:A*parityOp=parityOp*A):
 site i A*oddSite j B=oddSite j B*site i A:=by
 unfold site oddSite
 rw [←PiTensorProduct.map_mul,←PiTensorProduct.map_mul]
 apply congrArg PiTensorProduct.map
 funext k
 by_cases H:k=i
 · subst k
   rw [siteFamily_here]
   rcases lt_trichotomy i j with h|h|h
   · simpa [oddFamily_before _ _ _ h] using hP
   · subst j;simpa [oddFamily_here] using hA
   · simp [oddFamily_after _ _ _ h]
 · rw [siteFamily_else k i A H,one_mul,mul_one]
#print axioms actual_same_slot
#print axioms actual_distinct_slot
#print axioms actual_slot_comm
end AdS5CFT4.SUSY.Singleton.IndexDifferential
