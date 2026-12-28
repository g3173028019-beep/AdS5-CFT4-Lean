import AdS5CFT4.SUSY.ConformalSYMMixedGeometry
/-! Original Lorentzian four-coordinate slash sandwich on the
actual ten-dimensional Clifford carrier. The internal coordinates
of x are identically zero. Necessary for the two conformal-Q
bosonic bracket; no assumption of special conformal closure. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalSYM
open IIBSpin AdS5CFT4.Gauge

def xCov(x:Space→ℂ)(i:I10):ℂ:=∑μ:Space,x μ*metric (extIndex μ) i
def xContr(x:Space→ℂ)(i:I10):ℂ:=sig10 i*xCov x i
def lorSq(x:Space→ℂ):ℂ:=∑μ:Space,x μ*xCov x (extIndex μ)
lemma ext_metric(μ ν:Space):metric (extIndex μ) (extIndex ν)=
 (if μ=ν then sig10 (extIndex μ) else 0):=by
 have E:extIndex μ=extIndex ν↔μ=ν:=by simp [extIndex]
 unfold metric;rw [if_congr E rfl rfl]
lemma xCov_ext(x:Space→ℂ)(ν:Space):xCov x (extIndex ν)=sig10 (extIndex ν)*x ν:=by
 unfold xCov
 simp_rw [ext_metric,mul_ite,mul_zero]
 rw [Finset.sum_ite_eq' _ _ _]
 simp [mul_comm]
lemma xCov_int(x:Space→ℂ)(a:ScalarLabel):xCov x (intIndex a)=0:=by
 unfold xCov metric
 simp [ext_ne_int]
lemma xContr_ext(x:Space→ℂ)(ν:Space):xContr x (extIndex ν)=x ν:=by
 rw [xContr,xCov_ext,←mul_assoc,sig_sq,one_mul]
lemma xContr_int(x:Space→ℂ)(a:ScalarLabel):xContr x (intIndex a)=0:=by
 simp [xContr,xCov_int]
lemma lorSq_read(x:Space→ℂ):lorSq x=∑μ:Space,sig10 (extIndex μ)*x μ^2:=by
 unfold lorSq
 simp_rw [xCov_ext]
 apply Finset.sum_congr rfl;intro μ _;ring

lemma conf_anti_lower(x:Space→ℂ)(i:I10):confSlash x*lowerGamma i+lowerGamma i*confSlash x=
 (2*xCov x i) • (1:M32):=by
 calc
  _=∑μ:Space,x μ • (lowerGamma (extIndex μ)*lowerGamma i+lowerGamma i*lowerGamma (extIndex μ)):=by
    simp only [confSlash,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_add,Finset.sum_add_distrib]
  _=_:=by
    simp_rw [lower_cliff,smul_smul]
    rw [←Finset.sum_smul]
    apply congrArg (fun z:ℂ=>z • (1:M32))
    unfold xCov;rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro μ _;ring

lemma conf_anti_upper(x:Space→ℂ)(i:I10):confSlash x*g10 i+g10 i*confSlash x=
 (2*xContr x i) • (1:M32):=by
 have E:g10 i=sig10 i • lowerGamma i:=by rw [lowerGamma,smul_smul,sig_sq,one_smul]
 rw [E,mul_smul_comm,smul_mul_assoc,←smul_add,conf_anti_lower,smul_smul]
 apply congrArg (fun z:ℂ=>z • (1:M32));unfold xContr;ring

theorem conf_square(x:Space→ℂ):confSlash x*confSlash x=lorSq x • (1:M32):=by
 have H:confSlash x*confSlash x+confSlash x*confSlash x=(2*lorSq x) • (1:M32):=by
  calc
   _=confSlash x*(∑μ:Space,x μ • lowerGamma (extIndex μ))+
       (∑μ:Space,x μ • lowerGamma (extIndex μ))*confSlash x:=rfl
   _=∑μ:Space,x μ • (confSlash x*lowerGamma (extIndex μ)+lowerGamma (extIndex μ)*confSlash x):=by
     simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,smul_add,Finset.sum_add_distrib]
   _=_:=by
     simp_rw [conf_anti_lower,smul_smul]
     rw [←Finset.sum_smul]
     apply congrArg (fun z:ℂ=>z • (1:M32))
     unfold lorSq;rw [Finset.mul_sum]
     apply Finset.sum_congr rfl;intro μ _;ring
 calc
  _=(1/2:ℂ) • (confSlash x*confSlash x+confSlash x*confSlash x):=by module
  _=_:=by rw [H,smul_smul];apply congrArg (fun z:ℂ=>z • (1:M32));ring

theorem conf_sandwich(x:Space→ℂ)(i:I10):confSlash x*g10 i*confSlash x=
 (2*xContr x i) • confSlash x-lorSq x • g10 i:=by
 have H:=eq_sub_of_add_eq (conf_anti_upper x i)
 rw [H,sub_mul,smul_mul_assoc,one_mul,mul_assoc,conf_square,mul_smul_comm,mul_one]
lemma lower_charge(i:I10):(lowerGamma i)ᵀ*chargeC= -(chargeC*lowerGamma i):=by
 unfold lowerGamma
 rw [Matrix.transpose_smul,smul_mul_assoc,charge_intertwine,mul_smul_comm,smul_neg]
theorem conf_charge(x:Space→ℂ):(confSlash x)ᵀ*chargeC= -(chargeC*confSlash x):=by
 unfold confSlash;rw [Matrix.transpose_sum]
 simp only [Matrix.transpose_smul,Finset.sum_mul,smul_mul_assoc,lower_charge,smul_neg,Finset.sum_neg_distrib,Finset.mul_sum,mul_smul_comm]
#print axioms conf_square
#print axioms conf_sandwich
#print axioms conf_charge
end AdS5CFT4.SUSY.ClassicalSYM
