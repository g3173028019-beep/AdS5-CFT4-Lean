import AdS5CFT4.Perturbative.AdjointReggeDiskLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
noncomputable section
namespace AdS5CFT4.Protected.GlobalKKHKLL
open Real MeasureTheory
open AdS5CFT4.Perturbative.AdjointRegge (point diskLog coeff mode point_ne_pole actual_log_fourier coeff_abs mode_bound)

def boostA(a:ℝ):ℝ:=(cosh a+1)/2
def boostR(a:ℝ):ℝ:=sinh a/(cosh a+1)
lemma boostA_pos(a:ℝ):0<boostA a:=by unfold boostA;linarith [cosh_pos a]
lemma boostR_range{a:ℝ}(ha:0≤a):0≤boostR a∧boostR a<1:=by
 have P:0<cosh a+1:=by linarith [cosh_pos a]
 have S:0≤sinh a:=Real.sinh_nonneg_iff.mpr ha
 have C:sinh a<cosh a+1:=by nlinarith [cosh_sq_sub_sinh_sq a,cosh_pos a]
 exact ⟨div_nonneg S P.le,(div_lt_one P).mpr C⟩
lemma boost_coeff(a:ℝ):boostA a*(1+(boostR a)^2)=cosh a ∧ boostA a*(1-(boostR a)^2)=1 ∧ 2*boostA a*boostR a=sinh a:=by
 have P:cosh a+1≠0:=by linarith [cosh_pos a]
 unfold boostA boostR
 constructor
 · field_simp [P];nlinarith [cosh_sq_sub_sinh_sq a]
 constructor
 · field_simp [P];nlinarith [cosh_sq_sub_sinh_sq a]
 · field_simp [P]
def rotPhase(t:ℝ):ℂ:=Complex.exp ((t:ℂ)*Complex.I)
lemma rotPhase_mul(t u:ℝ):rotPhase t*rotPhase u=rotPhase (t+u):=by unfold rotPhase;rw [←Complex.exp_add];congr 1;push_cast;ring
lemma rotPhase_norm(t:ℝ):‖rotPhase t‖=1:=by simp [rotPhase,Complex.norm_exp,Complex.mul_re]
def boostTime(a t θ:ℝ):ℂ:=((cosh a*cos t+sinh a*cos θ:ℝ):ℂ)+((sin t:ℝ):ℂ)*Complex.I
def boostLambda(a t θ:ℝ):ℝ:=‖boostTime a t θ‖
def pairLog(r t θ:ℝ):ℝ:=(diskLog r (θ-t)+diskLog r (-θ-t))/2
lemma factor_row(r t θ:ℝ):rotPhase t*(1+point r (θ-t))*(1+point r (-θ-t))=
 rotPhase t+(r:ℂ)*(rotPhase θ+rotPhase (-θ))+(r:ℂ)^2*rotPhase (-t):=by
 change rotPhase t*(1+(r:ℂ)*rotPhase (θ-t))*(1+(r:ℂ)*rotPhase (-θ-t))=_
 calc
  _=rotPhase t+(r:ℂ)*(rotPhase t*rotPhase (θ-t)+rotPhase t*rotPhase (-θ-t))+(r:ℂ)^2*((rotPhase t*rotPhase (θ-t))*rotPhase (-θ-t)):=by ring
  _=_:=by rw [rotPhase_mul t (θ-t),rotPhase_mul t (-θ-t),show t+(θ-t)=θ by ring,show t+(-θ-t)=-θ by ring,rotPhase_mul,show θ+(-θ-t)=-t by ring]
/-- Literal time-plane norm of the boosted projective boundary vector. -/
theorem actual_boost_factor(a t θ:ℝ):boostTime a t θ=(boostA a:ℂ)*rotPhase t*(1+point (boostR a) (θ-t))*(1+point (boostR a) (-θ-t)):=by
 rw [mul_assoc (boostA a:ℂ),mul_assoc (boostA a:ℂ),factor_row]
 have H:=boost_coeff a
 apply Complex.ext
 · simp only [boostTime,rotPhase,Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,one_mul,mul_one,sub_zero,add_zero,zero_add,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,cos_neg,sin_neg,pow_two]
   linear_combination -cos t*H.1-cos θ*H.2.2
 · simp only [boostTime,rotPhase,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,one_mul,mul_one,sub_zero,add_zero,zero_add,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,cos_neg,sin_neg,pow_two]
   linear_combination -sin t*H.2.1
/-- No branch cut assumption on complex log: it is only the log of positive real norms. -/
theorem actual_boost_log{a:ℝ}(ha:0≤a)(t θ:ℝ):Real.log (boostLambda a t θ)=Real.log (boostA a)+pairLog (boostR a) t θ:=by
 have R:=boostR_range ha
 have E:‖1+point (boostR a) (θ-t)‖≠0:=norm_ne_zero_iff.mpr (point_ne_pole R.1 R.2 _)
 have F:‖1+point (boostR a) (-θ-t)‖≠0:=norm_ne_zero_iff.mpr (point_ne_pole R.1 R.2 _)
 unfold boostLambda pairLog diskLog
 rw [actual_boost_factor,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (boostA_pos a),rotPhase_norm,mul_one,
  Real.log_mul (mul_ne_zero (boostA_pos a).ne' E) F,Real.log_mul (boostA_pos a).ne' E,Real.log_pow,Real.log_pow]
 ring
#print axioms boost_coeff
#print axioms actual_boost_factor
#print axioms actual_boost_log
end AdS5CFT4.Protected.GlobalKKHKLL
