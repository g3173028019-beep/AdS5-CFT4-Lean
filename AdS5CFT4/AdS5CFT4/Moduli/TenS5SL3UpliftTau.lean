import AdS5CFT4.Moduli.TenS5SL3UpliftMetric
noncomputable section
namespace AdS5CFT4.Moduli.ChiralSL3
open Finset Matrix Real ChiralTTGeometry ChiralE6
open scoped Matrix BigOperators
abbrev TauMat:=Matrix (Fin 2) (Fin 2) ℝ
/-- BHS m^{αβ} reads the inverse generalized tensor block; I uses
Q (not P) with reversed active/passive order, J uses P and the
actual negative passive sign in signed basis. -/
def tensorI(Q:Mat3):TauMat:=!![Q 2 2,Q 2 1;Q 1 2,Q 1 1]
def tensorJ(P:Mat3):TauMat:=!![P 1 1,-P 1 2;-P 2 1,P 2 2]
def tauNumer(P Q:Mat3)(c s:ℝ):TauMat:=c•tensorI Q+s•tensorJ P
def rawTauNumer(P Q:Mat3)(y:Vec):TauMat:=fun α β=>∑i:Axis,∑j:Axis,y i*y j*sectorLower P Q (.inr (i,α)) (.inr (j,β))
def aWeight(P:Mat3)(c s:ℝ):ℝ:=P 0 0*c+s
def bWeight(Q:Mat3)(c s:ℝ):ℝ:=Q 0 0*s+c
lemma actual_lower_tensor_off(P Q:Mat3)(i j:Axis)(α β:Fin 2)(h:i≠j):sectorLower P Q (.inr (i,α)) (.inr (j,β))=0:=by simp [sectorLower,signedPush,newLabel,blockMat,h]
lemma actual_lower_tensor_axis(P Q:Mat3)(i:Axis)(α β:Fin 2):sectorLower P Q (.inr (i,α)) (.inr (i,β))=if i<3 then tensorI Q α β else tensorJ P α β:=by
 fin_cases α <;>fin_cases β <;>by_cases h:i<3
 all_goals simp [sectorLower,signedPush,newLabel,activeT,basisSign,bs,blockMat,atHalf,tensorI,tensorJ,h]
 all_goals split_ifs <;> ring
/-- Original Y_aY_b M^{aα,bβ} exact contraction, arbitrary sphere
point, with all cross-axis terms absent by literal lower matrix. -/
theorem actual_tauNumer_read(P Q:Mat3)(y:Vec):rawTauNumer P Q y=tauNumer P Q (lowDot y y) (highDot y y):=by
 ext α β;unfold rawTauNumer
 have E(i:Axis):(∑j:Axis,y i*y j*sectorLower P Q (.inr (i,α)) (.inr (j,β)))=y i*y i*(if i<3 then tensorI Q α β else tensorJ P α β):=by
   rw [sum_eq_single i]
   · rw [actual_lower_tensor_axis]
   · intro j _ hj;rw [actual_lower_tensor_off P Q i j α β hj.symm,mul_zero]
   · simp
 simp_rw [E]
 unfold tauNumer lowDot highDot
 rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,sum_mul,sum_mul,←sum_add_distrib]
 apply sum_congr rfl;intro i _;by_cases h:i<3 <;>simp [h]
/-- True scalar inverse relation yields cross determinant 1+pq,
where p=P00,q=Q00. Symmetric P,Q and P Q=1 explicit. -/
lemma actual_tau_cross_minor(P Q:Mat3)(symP:Pᵀ=P)(symQ:Qᵀ=Q)(hPQ:P*Q=1):Q 2 2*P 2 2+Q 1 1*P 1 1+Q 2 1*P 2 1+Q 1 2*P 1 2=1+P 0 0*Q 0 0:=by
 have E0:=congrArg (fun M:Mat3=>M 0 0) hPQ
 have E1:=congrArg (fun M:Mat3=>M 1 1) hPQ
 have E2:=congrArg (fun M:Mat3=>M 2 2) hPQ
 simp [Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply] at E0 E1 E2
 have P10:P 1 0=P 0 1:=by exact congrArg (fun M:Mat3=>M 0 1) symP
 have P20:P 2 0=P 0 2:=by exact congrArg (fun M:Mat3=>M 0 2) symP
 have P21:P 2 1=P 1 2:=by exact congrArg (fun M:Mat3=>M 1 2) symP
 have Q01:Q 0 1=Q 1 0:=by exact congrArg (fun M:Mat3=>M 1 0) symQ
 have Q02:Q 0 2=Q 2 0:=by exact congrArg (fun M:Mat3=>M 2 0) symQ
 have Q21:Q 2 1=Q 1 2:=by exact congrArg (fun M:Mat3=>M 1 2) symQ
 rw [P10,Q01,Q21] at E1
 rw [P20,Q02,P21] at E2
 rw [P21,Q21]
 linear_combination E1+E2-E0
/-- Exact determinant ties two independent original uplift rows:
co-metric eigenvalues a,b and inverse axio-dilaton numerator.
No perturbative expansion or field-dependent SL2 rescaling assumed. -/
theorem actual_tauNumer_det(P Q:Mat3)(symP:Pᵀ=P)(symQ:Qᵀ=Q)(hPQ:P*Q=1)(hQP:Q*P=1)(dp:P.det=1)(dq:Q.det=1)(c s:ℝ):(tauNumer P Q c s).det=aWeight P c s*bWeight Q c s:=by
 have A:=actual_SL3_cofactor Q P hQP dq
 have B:=actual_SL3_cofactor P Q hPQ dp
 have C:=actual_tau_cross_minor P Q symP symQ hPQ
 rw [Matrix.det_fin_two];norm_num [tauNumer,tensorI,tensorJ,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,aWeight,bWeight]
 linear_combination (-c^2)*A+(-s^2)*B+(c*s)*C
#print axioms actual_lower_tensor_axis
#print axioms actual_tauNumer_read
#print axioms actual_tau_cross_minor
#print axioms actual_tauNumer_det
end AdS5CFT4.Moduli.ChiralSL3
