import AdS5CFT4.Perturbative.QuarterBPSPhysical
import AdS5CFT4.Perturbative.TracelessVertex
/-! The missing literal ordinary-matrix evaluation of the
independently measured quarter-BPS polynomial. We use only
the seven already checked trace readouts; no rebuilding
the earlier long expanded norm certificate. -/
noncomputable section
namespace AdS5CFT4.Protected.QuarterLiteral
open Matrix Finset MvPolynomial
open AdS5CFT4.Perturbative AdS5CFT4.Perturbative.Quarter

def ctr{N:ℕ}(X:Mat (Fin N) ℂ):Mat (Fin N) ℂ:=X-Matrix.scalar (Fin N) (X.trace/(N:ℂ))
def B{N:ℕ}(X Y:Mat (Fin N) ℂ):ℂ:=(X*X).trace*(Y*Y).trace-((X*Y).trace)^2
def D{N:ℕ}(X Y:Mat (Fin N) ℂ):ℂ:=(X*X*Y*Y).trace-(X*Y*X*Y).trace

lemma ctr_pair{N:ℕ}(hN:N≠0)(X Y:Mat (Fin N) ℂ):
 (ctr X*ctr Y).trace=(X*Y).trace-X.trace*Y.trace/(N:ℂ):=by
 have hn:(N:ℂ)≠0:=by exact_mod_cast hN
 have left(c:ℂ)(M:Mat (Fin N) ℂ):(Matrix.scalar (Fin N) c*M).trace=c*M.trace:=by
   simp [Matrix.scalar_apply,Matrix.diagonal_mul,Matrix.trace,Finset.mul_sum]
 have right(c:ℂ)(M:Mat (Fin N) ℂ):(M*Matrix.scalar (Fin N) c).trace=M.trace*c:=by
   rw [Matrix.trace_mul_comm,left,mul_comm]
 simp only [ctr,sub_mul,mul_sub,Matrix.trace_sub]
 rw [right,left,left]
 simp only [Matrix.scalar_apply,Matrix.trace_diagonal,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
 field_simp [hn] <;>ring

lemma D_comm{N:ℕ}(X Y:Mat (Fin N) ℂ):
 ((X*Y-Y*X)*(X*Y-Y*X)).trace= -2*D X Y:=by
 have A:((X*Y)*(Y*X)).trace=(X*X*Y*Y).trace:=by
   rw [←mul_assoc,Matrix.trace_mul_comm _ X]
   simp [mul_assoc]
 have B:((Y*X)*(X*Y)).trace=(X*X*Y*Y).trace:=by rw [Matrix.trace_mul_comm,A]
 have C:((Y*X)*(Y*X)).trace=(X*Y*X*Y).trace:=by
   rw [←mul_assoc,Matrix.trace_mul_comm _ X]
   simp [mul_assoc]
 rw [sub_mul,mul_sub,mul_sub,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_sub,A,B,C]
 unfold D
 simp only [mul_assoc]
 ring

lemma ctr_D{N:ℕ}(X Y:Mat (Fin N) ℂ):D (ctr X) (ctr Y)=D X Y:=by
 have H:=bracket_sub_scalar X Y (X.trace/(N:ℂ)) (Y.trace/(N:ℂ))
   (fun i j=>mul_comm _ _) (fun i j=>mul_comm _ _) (mul_comm _ _)
 have E:=congrArg (fun M:Mat (Fin N) ℂ=>(M*M).trace) H
 change ((ctr X*ctr Y-ctr Y*ctr X)*(ctr X*ctr Y-ctr Y*ctr X)).trace=((X*Y-Y*X)*(X*Y-Y*X)).trace at E
 rw [D_comm,D_comm] at E
 linear_combination -E/2

lemma read_const{N:ℕ}(X Y:Mat (Fin N) ℂ)(a:ℂ):readAt X Y (C a)=a:=by simp [readAt]

theorem actual_ctr_readout{N:ℕ}(hN:N≠0)(X Y:Mat (Fin N) ℂ):
 readAt X Y (physicalP N)=B (ctr X) (ctr Y)-2/(N:ℂ)*D (ctr X) (ctr Y):=by
 have hn:(N:ℂ)≠0:=by exact_mod_cast hN
 unfold B
 rw [ctr_pair hN,ctr_pair hN,ctr_pair hN,ctr_D]
 unfold physicalP
 simp only [map_sum,map_mul,read_const]
 norm_num [pC,traces,Fin.sum_univ_succ,blockFour,alternatingFour,obs_at,valueWord,Matrix.mul_one,D] 
 simp only [mul_assoc]
 field_simp [hn] <;>ring

#print axioms actual_ctr_readout
end AdS5CFT4.Protected.QuarterLiteral
