import AdS5CFT4.SUSY.VafaWittenScalarForms
import AdS5CFT4.SUSY.KapustinWittenFields
/-! The actual quadratic 2-form in VW equation (Labastida–
Lozano hep-th/9702106 eq.3.1). The contraction uses both
oriented slots, in particular B_{i k} B_{k j}, not
B_{i k} B_{j k}. Derive the precise self-dual components on
arbitrary finite-colour smooth matrices.
-/
noncomputable section
open scoped Matrix BigOperators
namespace AdS5CFT4.SUSY.VafaWitten
open KapustinWitten AdS5CFT4.Gauge
variable {N:ℕ}
abbrev Three(N:ℕ):=Fin 3→M N
def Bmat(b:Three N)(i j:Ix):M N:=
 (!![0,b 0,b 1,b 2;-b 0,0,b 2,-b 1;-b 1,-b 2,0,b 0;-b 2,b 1,-b 0,0] : Matrix Ix Ix (M N)) i j
theorem Bmat_actual(b:Three N)(i j:Ix):Bmat b i j=liftTwo (sdThree b) i j:=by
 fin_cases i <;>fin_cases j <;>simp [Bmat,liftTwo,row,col,sdThree,Fin.sum_univ_succ]
def bQuadratic(b:Three N)(i j:Ix):M N:=∑k:Ix,bracket (Bmat b i k) (Bmat b k j)
def cycB(b:Three N):Three N:=
 ![-2 • bracket (b 1) (b 2),-2 • bracket (b 2) (b 0),-2 • bracket (b 0) (b 1)]
theorem quadratic_actual(b:Three N)(i j:Ix):
 bQuadratic b i j=Bmat (cycB b) i j:=by
 fin_cases i <;>fin_cases j <;>
 simp [bQuadratic,Bmat,cycB,Fin.sum_univ_four,bracket,Matrix.mul_neg,Matrix.neg_mul,
  two_smul,sub_eq_add_neg] <;>abel
theorem quadratic_sd(b:Three N):star2 (slots (bQuadratic b))=slots (bQuadratic b):=by
 have E:slots (bQuadratic b)=sdThree (cycB b):=by
  funext k;rw [slots,quadratic_actual,Bmat_actual]
  exact congrFun (lift_slots (sdThree (cycB b))) k
 rw [E,sdThree_star]
def cBracket(b:Three N)(C:M N)(i j:Ix):M N:=bracket (Bmat b i j) C
theorem cBracket_actual(b:Three N)(C:M N)(i j:Ix):
 cBracket b C i j=Bmat (fun a=>bracket (b a) C) i j:=by
 fin_cases i <;>fin_cases j <;>simp [cBracket,Bmat,bracket,Matrix.neg_mul,Matrix.mul_neg,neg_sub] <;>abel
theorem cBracket_sd(b:Three N)(C:M N):star2 (slots (cBracket b C))=slots (cBracket b C):=by
 have E:slots (cBracket b C)=sdThree (fun a=>bracket (b a) C):=by
  funext k;rw [slots,cBracket_actual,Bmat_actual]
  exact congrFun (lift_slots (sdThree (fun a=>bracket (b a) C))) k
 rw [E,sdThree_star]
#print axioms Bmat_actual
#print axioms quadratic_actual
#print axioms quadratic_sd
#print axioms cBracket_sd
end AdS5CFT4.SUSY.VafaWitten
