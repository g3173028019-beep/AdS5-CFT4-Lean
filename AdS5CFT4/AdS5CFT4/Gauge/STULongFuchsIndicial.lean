import AdS5CFT4.Gauge.STULongFuchsState
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-! Exact horizon residue blocks. Six physical matter pairs have
indicial eigenvalues 0 and -2ν. The metric block shifted by any
Taylor order has determinant Δ_H m(m+1)(m+1/2), m=n+ν.
The three apparent metric exponents are negative gauge-like
singular directions, not additional regular independent modes. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset Matrix
open scoped BigOperators
def valIndex(i:Fin 6):Fin 15:=⟨3+2*i.val,by omega⟩
def velIndex(i:Fin 6):Fin 15:=⟨4+2*i.val,by omega⟩
theorem indicial_matter_pair(J:HorCoeff)(s k ν:ℂ)(E:J.ell=1)(EQ:∀i:N,J.ellq i=1)
    (F:J.D*s^2/J.A=ν^2)(a:State15)(i:Fin 6):
    horRHS J 0 s k ν a (valIndex i)=a (velIndex i)-ν*a (valIndex i)∧
    horRHS J 0 s k ν a (velIndex i)=ν^2*a (valIndex i)-ν*a (velIndex i):=by
  have HF:horFreq J 0 (stateFields s k a)=ν^2:=by
    unfold horFreq;norm_num [stateFields]
    linear_combination F
  have HB(d:TripleC):horBAccel J 0 (stateFields s k a) d=
      ν^2*(stateFields s k a).b.val-(stateFields s k a).b.dr:=by
    unfold horBAccel;rw [HF,E];ring
  have HX(d:TripleC)(j:N):horXAccel J 0 (stateFields s k a) d j=
      ν^2*((stateFields s k a).x j).val-((stateFields s k a).x j).dr:=by
    unfold horXAccel;rw [HF,E];ring
  have HQ(j:N):horQAccel J 0 (stateFields s k a) j=
      ν^2*((stateFields s k a).q j).val-((stateFields s k a).q j).dr:=by
    unfold horQAccel;rw [HF,EQ];ring
  fin_cases i <;>simp only [horRHS,horNumerator,HB,HX,HQ]
  all_goals norm_num [valIndex,velIndex,weight,stateFields] <;>ring
def shiftMetric(J:HorCoeff)(s p m:ℂ):Matrix N N ℂ:=
  !![0,p*m/J.C,-s*(m+1/2);-p*(m+1/2),-s*(m+1)/J.A,0;
    J.γ*m+2*J.D*p^2/J.C,4*J.D*s*p/(J.A*J.C),m+1-2*J.D*s^2/J.A]
theorem true_shift_det(J:HorCoeff)(s p m:ℂ)(na:J.A≠0)(nc:J.C≠0)(E:J.α=1):
    (shiftMetric J s p m).det=horDet J s p*m*(m+1)*(m+1/2):=by
  rw [Matrix.det_fin_three]
  norm_num [shiftMetric,horDet,E]
  field_simp [na,nc] <;>ring
def metVec(a:State15):N→ℂ:=![a 0,a 1,a 2]
def horMatterAtH(J:HorCoeff)(F:FourierFields):N→ℂ:=
  ![12*J.Bp*F.s*F.b.val+(∑i:N,J.xp i*F.s*(F.x i).val),
    ∑i:N,J.Y0 i*J.q i*(F.q i).dr,
    24*J.Bp*F.b.dr+2*(∑i:N,J.xp i*(F.x i).dr)+
    2*J.D*(∑i:N,horUForce J F i)-J.D*(∑i:N,horQForce J 0 F i)]
def shiftedDer(J:HorCoeff)(s k m:ℂ)(a:State15):TripleC:=⟨m*a 0,(m+1)*a 1,(m+1)*a 2⟩
theorem true_shift_read(J:HorCoeff)(s k m:ℂ)(E:J.α=1)(a:State15):
    horLin J s (Complex.I*k) (shiftedDer J s k m a)=horSource J 0 (stateFields s k a)↔
      shiftMetric J s (Complex.I*k) m *ᵥ metVec a=horMatterAtH J (stateFields s k a):=by
  constructor
  · intro H
    have U:=congrArg TripleC.u H
    have V:=congrArg TripleC.v H
    have W:=congrArg TripleC.w H
    funext i;fin_cases i
    · norm_num [horLin,shiftedDer,horSource,E,mom,stateFields,Fin.sum_univ_three] at U
      norm_num [shiftMetric,Matrix.mulVec,dotProduct,metVec,horMatterAtH,mom,stateFields,Fin.sum_univ_three]
      linear_combination U
    · norm_num [horLin,shiftedDer,horSource,E,mom,stateFields,Fin.sum_univ_three] at V
      norm_num [shiftMetric,Matrix.mulVec,dotProduct,metVec,horMatterAtH,mom,stateFields,Fin.sum_univ_three]
      linear_combination V
    · norm_num [horLin,shiftedDer,horSource,E,mom,stateFields,Fin.sum_univ_three] at W
      norm_num [shiftMetric,Matrix.mulVec,dotProduct,metVec,horMatterAtH,mom,stateFields,Fin.sum_univ_three]
      linear_combination W
  · intro H
    have U:=congrFun H 0
    have V:=congrFun H 1
    have W:=congrFun H 2
    apply triple_ext
    · norm_num [shiftMetric,Matrix.mulVec,dotProduct,metVec,horMatterAtH,mom,stateFields,Fin.sum_univ_three] at U
      norm_num [horLin,shiftedDer,horSource,E,mom,stateFields,Fin.sum_univ_three]
      linear_combination U
    · norm_num [shiftMetric,Matrix.mulVec,dotProduct,metVec,horMatterAtH,mom,stateFields,Fin.sum_univ_three] at V
      norm_num [horLin,shiftedDer,horSource,E,mom,stateFields,Fin.sum_univ_three]
      linear_combination V
    · norm_num [shiftMetric,Matrix.mulVec,dotProduct,metVec,horMatterAtH,mom,stateFields,Fin.sum_univ_three] at W
      norm_num [horLin,shiftedDer,horSource,E,mom,stateFields,Fin.sum_univ_three]
      linear_combination W
theorem shift_nonzero(J:HorCoeff)(s p m:ℂ)(na:J.A≠0)(nc:J.C≠0)(E:J.α=1)(nd:horDet J s p≠0)
    (hm:0<m.re):(shiftMetric J s p m).det≠0:=by
  rw [true_shift_det J s p m na nc E]
  have M:m≠0:=by intro Z;rw [Z] at hm;norm_num at hm
  have M1:m+1≠0:=by
    intro Z;have R:=congrArg Complex.re Z;norm_num [Complex.add_re] at R;linarith
  have Mhalf:m+(1/2:ℂ)≠0:=by
    intro Z;have R:=congrArg Complex.re Z;norm_num [Complex.add_re,Complex.div_re,Complex.normSq] at R;linarith
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero nd M) M1) Mhalf
#print axioms indicial_matter_pair
#print axioms true_shift_det
#print axioms true_shift_read
#print axioms shift_nonzero
end AdS5CFT4.Gauge.STULongDual
