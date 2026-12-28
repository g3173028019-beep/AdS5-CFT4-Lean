import AdS5CFT4.SUSY.ConformalSYMSpecialVector
/-! Genuine S/S two-extra-gaugino-term coefficient and the
original symmetric odd bracket on a finite colour module.
The actual lower Clifford triple reversal provides the
scalar Weyl factor of the special conformal vector. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalSYM
open IIBSpin AdS5CFT4.Gauge

def lowerVectorBil(s η:V32)(i:I10):ℂ:=bil s η (chargeC*lowerGamma i)
lemma lowerVector_read(s η:V32)(i:I10):
 lowerVectorBil s η i=sig10 i*vectorBil s η i:=by
 unfold lowerVectorBil lowerGamma vectorBil
 rw [mul_smul_comm,bil_smul]
lemma lower_triple_reverse(i j k:I10):
 (chargeC*lowerGamma i*lowerGamma j*lowerGamma k)ᵀ=
 chargeC*lowerGamma k*lowerGamma j*lowerGamma i:=by
 calc
  _=(lowerGamma k)ᵀ*((lowerGamma j)ᵀ*((lowerGamma i)ᵀ*chargeCᵀ)):=by simp only [Matrix.transpose_mul]
  _=(lowerGamma k)ᵀ*((lowerGamma j)ᵀ*(chargeC*lowerGamma i)):=by rw [charge_skew,mul_neg,lower_charge,neg_neg]
  _=(lowerGamma k)ᵀ*(-(chargeC*lowerGamma j)*lowerGamma i):=by rw [show (lowerGamma j)ᵀ*(chargeC*lowerGamma i)=((lowerGamma j)ᵀ*chargeC)*lowerGamma i by noncomm_ring,lower_charge]
  _=-((lowerGamma k)ᵀ*chargeC*lowerGamma j*lowerGamma i):=by noncomm_ring
  _=_:=by rw [lower_charge,neg_mul,neg_mul,neg_neg]
lemma lower_triple_cliff(i j k:I10):
 lowerGamma i*lowerGamma j*lowerGamma k+lowerGamma k*lowerGamma j*lowerGamma i=
 (2*metric i j) • lowerGamma k-(2*metric i k) • lowerGamma j+(2*metric j k) • lowerGamma i:=by
 calc
  _=(lowerGamma i*lowerGamma j+lowerGamma j*lowerGamma i)*lowerGamma k-
     lowerGamma j*(lowerGamma i*lowerGamma k+lowerGamma k*lowerGamma i)+
     (lowerGamma j*lowerGamma k+lowerGamma k*lowerGamma j)*lowerGamma i:=by noncomm_ring
  _=_:=by simp [lower_cliff,smul_mul_assoc,mul_smul_comm]
lemma lower_triple_symm(s η:V32)(i j k:I10):
 bil s η (chargeC*lowerGamma i*lowerGamma j*lowerGamma k)+
 bil η s (chargeC*lowerGamma i*lowerGamma j*lowerGamma k)=
 2*metric i j*lowerVectorBil s η k-2*metric i k*lowerVectorBil s η j+
 2*metric j k*lowerVectorBil s η i:=by
 rw [bil_swap s η,lower_triple_reverse,←bil_add,
  show chargeC*lowerGamma i*lowerGamma j*lowerGamma k+chargeC*lowerGamma k*lowerGamma j*lowerGamma i=
    chargeC*(lowerGamma i*lowerGamma j*lowerGamma k+lowerGamma k*lowerGamma j*lowerGamma i) by noncomm_ring,lower_triple_cliff]
 simp [mul_add,mul_sub,mul_smul_comm,bil_add,bil_sub,bil_smul,lowerVectorBil]

def specialCorrection(s η:V32)(x:Space→ℂ)(i:I10)(a:ScalarLabel):ℂ:=
 scalarCorrectionCoeff (confParameter x s) η i a+scalarCorrectionCoeff (confParameter x η) s i a
lemma scalarCorrection_expanded(s η:V32)(x:Space→ℂ)(i:I10)(a:ScalarLabel):
 scalarCorrectionCoeff (confParameter x s) η i a=
 2*bil s η (chargeC*confSlash x*lowerGamma i*lowerGamma (intIndex a)):=by
 rw [internal_correction, mixedTensor,confParameter,bil_leftMatrix]
 rw [show (confSlash x)ᵀ*(chargeC*lowerGamma i*lowerGamma (intIndex a))=
    -(chargeC*confSlash x*lowerGamma i*lowerGamma (intIndex a)) by
    rw [←mul_assoc,←mul_assoc,conf_charge];noncomm_ring,bil_negMatrix]
 ring

theorem actual_special_correction(s η:V32)(x:Space→ℂ)(i:I10)(a:ScalarLabel):
 specialCorrection s η x i a=
 -2*xCov x i*velocity s η (intIndex a)-2*metric i (intIndex a)*specialDot s η x:=by
 -- The following calculation combines the two oriented finite sums.
 unfold specialCorrection
 rw [scalarCorrection_expanded,scalarCorrection_expanded]
 have E:∀u v:V32, bil u v (chargeC*confSlash x*lowerGamma i*lowerGamma (intIndex a))=
   ∑μ:Space,x μ*bil u v (chargeC*lowerGamma (extIndex μ)*lowerGamma i*lowerGamma (intIndex a)):=by
  intro u v
  unfold confSlash
  simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,bil_sumMatrix,bil_smul]
 rw [E,E,←mul_add,←Finset.sum_add_distrib,Finset.mul_sum]
 have H(μ:Space):metric (extIndex μ) (intIndex a)=0:=by simp [metric,ext_ne_int]
 calc
  _=∑μ:Space,(4*(x μ*metric (extIndex μ) i)*lowerVectorBil s η (intIndex a)+
       4*metric i (intIndex a)*(x μ*lowerVectorBil s η (extIndex μ))):=by
   apply Finset.sum_congr rfl;intro μ _
   rw [←mul_add,lower_triple_symm,H μ]
   ring
  _=4*xCov x i*lowerVectorBil s η (intIndex a)+
       4*metric i (intIndex a)*(∑μ:Space,x μ*lowerVectorBil s η (extIndex μ)):=by
   unfold xCov
   rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
  _=_:=by
   rw [lowerVector_read,internal_sig,one_mul]
   unfold specialDot velocity
   simp_rw [lowerVector_read]
   rw [show ∑μ:Space,x μ*sig10 (extIndex μ)*(-2*vectorBil s η (extIndex μ))=
      -2*∑μ:Space,x μ*(sig10 (extIndex μ)*vectorBil s η (extIndex μ)) by
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro μ _;ring]
   ring

variable {X:Type*}[AddCommGroup X][Module ℂ X]
def specialBracket(s η:V32)(x:Space→ℂ)(F:I10→I10→X)(Y:ScalarLabel→X)(i:I10):X:=
 deltaGauge (confParameter x s) (confGaugino x η F Y) i+
 deltaGauge (confParameter x η) (confGaugino x s F Y) i

theorem actual_special_bracket(s η:V32)(x:Space→ℂ)(F:I10→I10→X)(Y:ScalarLabel→X)
 (sk:∀j k,F j k= -F k j)(diag:∀j,F j j=0)(i:I10):
 specialBracket s η x F Y i=
 (∑j:I10,specialV s η x j • F j i)+
 ∑a:ScalarLabel,specialCorrection s η x i a • Y a:=by
 have E(u v:V32):deltaGauge (confParameter x u) (confGaugino x v F Y) i=
   deltaGauge (confParameter x u) (deltaGaugino (confParameter x v) F) i+
   deltaGauge (confParameter x u) (confExtra v Y) i:=by
  simp [confGaugino,deltaGauge,smul_add,Finset.sum_add_distrib]
 unfold specialBracket
 rw [E,E]
 calc
  _=oddBracket (confParameter x s) (confParameter x η) F i+
    (deltaGauge (confParameter x s) (confExtra η Y) i+
     deltaGauge (confParameter x η) (confExtra s Y) i):=by unfold oddBracket;abel
  _=_:=by
    rw [gauge_field_closes _ _ F sk diag,actual_extra,actual_extra,←Finset.sum_add_distrib]
    simp_rw [←add_smul]
    rfl
#print axioms actual_special_correction
#print axioms actual_special_bracket
end AdS5CFT4.SUSY.ClassicalSYM
