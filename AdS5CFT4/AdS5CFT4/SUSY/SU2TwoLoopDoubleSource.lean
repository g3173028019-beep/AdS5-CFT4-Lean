import AdS5CFT4.SUSY.SU2TwoLoopDoubleVertex
import AdS5CFT4.SUSY.SU2TwoLoopDoublePair
import AdS5CFT4.SUSY.SU2TwoLoopSourceRead
/-! Actual nonplanar D4 join of the two independent double
trace inputs. The resulting single trace is suppressed
by 1/N in the conventional normalized two-loop operator
D4/N². This is an independent finite-color original
matrix differential derivation, not a planar spectrum. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SU2TwoLoop
open SL2Finite
set_option backward.isDefEq.respectTransparency false
def C4(N:ℕ):Poly 2 N:=T22 N 0 0 1 1
def E4(N:ℕ):Poly 2 N:=T22 N 0 1 0 1
lemma Kzp(N:ℕ):Kjoin 0 1 1 0=2*(N:Poly 2 N)*dif N:=by
 unfold Kjoin
 change (N:Poly 2 N)*trace (P*br Z (br P Z))=_
 rw [br,Matrix.mul_sub,Matrix.trace_sub]
 rw [←mul_assoc P Z _,←mul_assoc P (br P Z) _,trPZC,cReadPZ]
 ring
lemma Kpz(N:ℕ):Kjoin 0 1 0 1= -2*(N:Poly 2 N)*dif N:=by
 unfold Kjoin
 change (N:Poly 2 N)*trace (Z*br P (br P Z))=_
 rw [br,Matrix.mul_sub,Matrix.trace_sub]
 rw [←mul_assoc Z P _,←mul_assoc Z (br P Z) _,trZPC,cReadZP]
 ring
lemma joinPP(N:ℕ):join2 (N:=N) 0 1 0 1=2*dif N:=by
 unfold join2
 change trace (br P Z*br (P (N:=N)) Z)=_
 have H:br P Z*br (P (N:=N)) Z=P*Z*br P Z-Z*P*br P Z:=by unfold br;noncomm_ring
 rw [H,Matrix.trace_sub,trPZC,trZPC];ring
lemma joinZZ(N:ℕ):join2 (N:=N) 0 1 1 0= -2*dif N:=by
 unfold join2
 have H:br (Z (N:=N)) P= -(br P Z):=by unfold br;abel
 rw [show br (S 1) (S 0)=br (Z (N:=N)) P by rfl,H,mul_neg,Matrix.trace_neg]
 change -(join2 (N:=N) 0 1 0 1)=_
 rw [joinPP];ring
lemma U3_C_z(N:ℕ):U3 0 1 1 (C4 N)= -8*(N:Poly 2 N)*dif N:=by
 rw [C4,actual_U3_T22]
 norm_num [join3Cut,δ]
 simp only [Kzp,Kpz]
 simp only [MvPolynomial.smul_eq_C_mul,map_ofNat]
 ring
lemma U3_C_p(N:ℕ):U3 0 1 0 (C4 N)= -8*(N:Poly 2 N)*dif N:=by
 rw [C4,actual_U3_T22]
 norm_num [join3Cut,δ]
 simp only [Kzp,Kpz]
 simp only [MvPolynomial.smul_eq_C_mul,map_ofNat]
 ring
lemma U3_E_z(N:ℕ):U3 0 1 1 (E4 N)=4*(N:Poly 2 N)*dif N:=by
 rw [E4,actual_U3_T22]
 norm_num [join3Cut,δ]
 simp only [Kzp,Kpz]
 ring
lemma U3_E_p(N:ℕ):U3 0 1 0 (E4 N)=4*(N:Poly 2 N)*dif N:=by
 rw [E4,actual_U3_T22]
 norm_num [join3Cut,δ]
 simp only [Kzp,Kpz]
 ring
lemma U2_C(N:ℕ):U2 0 1 (C4 N)=8*dif N:=by
 rw [C4,actual_U2_T22]
 norm_num [join2Cut,δ]
 simp only [joinPP]
 ring
lemma U2_E(N:ℕ):U2 0 1 (E4 N)= -4*dif N:=by
 rw [E4,actual_U2_T22]
 norm_num [join2Cut,δ]
 simp only [joinZZ]
 ring
theorem D4_C(N:ℕ):D4 (C4 N)=64*(N:Poly 2 N)*dif N:=by
 rw [D4,Q4_read,U3_C_z,U3_C_p,D2,U2_C]
 ring
theorem D4_E(N:ℕ):D4 (E4 N)= -32*(N:Poly 2 N)*dif N:=by
 rw [D4,Q4_read,U3_E_z,U3_E_p,D2,U2_E]
 ring
#print axioms D4_C
#print axioms D4_E
end AdS5CFT4.SUSY.SU2TwoLoop
