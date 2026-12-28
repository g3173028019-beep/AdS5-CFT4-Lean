import AdS5CFT4.Protected.BKSLongCenteredRLow
import AdS5CFT4.Protected.BKSLongCenteredVRead
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (trace_br_first)
open scoped Classical BigOperators
variable {N:ℕ}
lemma nc_trace_variation4{R:Type*}[CommRing R](A X D E:Mat N R):trace (((D*X+A*E)*A+A*X*D)*X+A*X*A*E)=2*trace (D*X*A*X)+2*trace (E*A*X*A):=by
 have T:trace (A*E*A*X)=trace (E*A*X*A):=by
   calc
    _=trace (A*(E*A*X)):=by simp only [Matrix.mul_assoc]
    _=_:=Matrix.trace_mul_comm A (E*A*X)
 have U:trace (A*X*D*X)=trace (D*X*A*X):=by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (A*X) (D*X)
 have V:trace (A*X*A*E)=trace (E*A*X*A):=by rw [Matrix.trace_mul_comm (A*X*A) E];simp only [Matrix.mul_assoc]
 simp only [add_mul,Matrix.trace_add,T,U,V];ring
lemma ncS4_dm(a:Fin 2)(p:Ix N):pderiv (a,p) (ncS4 N)=2*trace (dm a p (ncC N)*S 0*ncC N*S 0)+2*trace (dm a p (S 0)*ncC N*S 0*ncC N):=by rw [ncS4,dm_trace,dm_mul,dm_mul,dm_mul,nc_trace_variation4]
lemma ncC_dm_centerX(p:Ix N):dm 0 p (ncC N)=br (E p) (S 1):=by rw [ncC_center,inv_comm_dmX]
lemma ncC_dm_centerY(p:Ix N):dm 1 p (ncC N)=br (S 0) (E p):=by rw [ncC_center,inv_comm_dmY];unfold br;abel
lemma nc_trace_PE_left{R:Type*}[CommRing R](α:R)(A:Mat N R)(p:Ix N):trace (PE α p*A)=A p.2 p.1-(α*trace A)*(if p.1=p.2 then 1 else 0):=by unfold PE;rw [sub_mul,Matrix.trace_sub,smul_mul_assoc,Matrix.one_mul,Matrix.trace_smul,smul_eq_mul,nc_trace_Eleft];rw [nc_unit_trace];ring
def ncF5(N:ℕ):Poly 2 N:=trace (ncC N*S (N:=N) (0:Fin 2)*ncC N)
lemma ncGrad_SX:ncGrad 0 (ncS4 N)=(2:ℂ)•(br (S 1) (S 0*ncC N*S 0)+ncC N*S 0*ncC N)-(2*ic 2 N*ncF5 N)•1:=by
 apply Matrix.ext;intro i j
 rw [ncGrad,ncS4_dm,ncC_dm_centerX,dm_S]
 simp only [δ,if_true,one_smul,Matrix.mul_assoc]
 rw [trace_br_first (E (j,i)) (S (N:=N) (1:Fin 2)) (S 0*(ncC N*S 0)),nc_trace_Eleft,nc_trace_PE_left]
 simp only [ncF5,Matrix.mul_assoc,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,MvPolynomial.smul_eq_C_mul,map_ofNat,show MvPolynomial.C (2:ℂ)=(2:Poly 2 N) by exact map_ofNat MvPolynomial.C 2,Matrix.one_apply]
 by_cases h:i=j
 · subst j;simp <;>ring
 · simp [h,Ne.symm h] <;>ring
lemma ncGrad_SY:ncGrad 1 (ncS4 N)=(2:ℂ)•br (S (N:=N) (0:Fin 2)*ncC N*S 0) (S 0):=by
 apply Matrix.ext;intro i j
 rw [ncGrad,ncS4_dm,ncC_dm_centerY,dm_S]
 simp only [δ,if_neg (show (1:Fin 2)≠0 by decide),zero_smul,zero_mul,Matrix.trace_zero,mul_zero,add_zero,Matrix.mul_assoc]
 rw [trace_br_sew (S (N:=N) (0:Fin 2)) (E (j,i)) (S 0*(ncC N*S 0)),nc_trace_Eleft]
 simp only [Matrix.mul_assoc,Matrix.smul_apply,MvPolynomial.smul_eq_C_mul,show MvPolynomial.C (2:ℂ)=(2:Poly 2 N) by exact map_ofNat MvPolynomial.C 2]
lemma ncGrad_F5Y:ncGrad 1 (ncF5 N)=br (ncC N) (S (N:=N) (0:Fin 2)*S 0):=by
 apply Matrix.ext;intro i j
 rw [ncGrad,ncF5,dm_trace,dm_mul,dm_mul,ncC_dm_centerY,dm_S]
 simp only [δ,if_neg (show (1:Fin 2)≠0 by decide),zero_smul,mul_zero,zero_mul,add_zero,add_mul,Matrix.trace_add]
 rw [Matrix.mul_assoc (br (S (N:=N) (0:Fin 2)) (E (j,i))) (S 0) (ncC N),Matrix.trace_mul_comm (ncC N*S 0) (br (S 0) (E (j,i))),trace_br_sew,trace_br_sew,nc_trace_Eleft,nc_trace_Eleft]
 have H:br (S (N:=N) (0:Fin 2)*ncC N) (S 0)+br (ncC N*S 0) (S 0)=br (ncC N) (S 0*S 0):=by unfold br;noncomm_ring
 exact congrArg (fun M:Mat N (Poly 2 N)=>M i j) H
#print axioms ncGrad_SX
#print axioms ncGrad_SY
#print axioms ncGrad_F5Y
end AdS5CFT4.Protected.TwoLoopBPS
