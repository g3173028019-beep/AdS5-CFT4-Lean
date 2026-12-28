import AdS5CFT4.Gauge.FLRWConformalSymplectic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
/-! Selected conformal positive-frequency normalized complex time
mode. Its physical Hilbert-space interpretation requires the free
conformal vacuum prescription and the usual spatial Fourier
normalization; this is not a particle-number definition for all
observers, nor a theorem for interacting fields. -/
noncomputable section
namespace AdS5CFT4.Gauge.FLRW
open Complex
open scoped ComplexConjugate

def positiveCombination(q r:ℝ):ℂ:=((q:ℂ)-Complex.I*(r:ℂ))/(Real.sqrt 2:ℂ)
def positiveTimeMode(a η:ℝ→ℝ)(k t:ℝ):ℂ:=
  positiveCombination (conformalMode a η (flatCos k) t) (conformalMode a η (flatSin k) t)

theorem true_positive_combination_jet {q r:ℝ→ℝ}{t u v:ℝ}
    (dq:HasDerivAt q u t)(dr:HasDerivAt r v t):
    HasDerivAt (fun y=>positiveCombination (q y) (r y)) (positiveCombination u v) t:=by
  exact ((dq.ofReal_comp.fun_sub (dr.ofReal_comp.const_mul Complex.I)).div_const _)

theorem actual_positive_combination_norm (A q r u v:ℝ):
    Complex.I*(A:ℂ)*(conj (positiveCombination q r)*positiveCombination u v-
      conj (positiveCombination u v)*positiveCombination q r)=
      ((A*(q*v-u*r):ℝ):ℂ):=by
  have n:Real.sqrt 2≠0:=(Real.sqrt_pos.mpr (by norm_num)).ne'
  apply Complex.ext <;>simp [positiveCombination,Complex.mul_re,Complex.mul_im,Complex.sub_re,
    Complex.sub_im,Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.conj_re,Complex.conj_im] <;>
    field_simp [n] <;>rw [Real.sq_sqrt (by norm_num)] <;>ring <;>simp

def positiveKGNorm(a:ℝ→ℝ)(x:X4)(Q:ℝ→ℂ):ℂ:=
  Complex.I*(actualSliceVolume a x:ℂ)*
    (conj (Q (x 0))*deriv Q (x 0)-conj (deriv Q (x 0))*Q (x 0))

theorem actual_positive_KG_unit {a v η:ℝ→ℝ}{x:X4}{k:ℝ}
    (kp:0<k)(ap:0<a (x 0))(da:HasDerivAt a (v (x 0)) (x 0))
    (dη:HasDerivAt η (1/a (x 0)) (x 0)):
    positiveKGNorm a x (positiveTimeMode a η k)=1:=by
  let q:=conformalMode a η (flatCos k)
  let r:=conformalMode a η (flatSin k)
  let u:=conformalVelocity a v η (flatCos k) (flatCosVel k) (x 0)
  let s:=conformalVelocity a v η (flatSin k) (flatSinVel k) (x 0)
  have dq:HasDerivAt q u (x 0):=actual_conformal_velocity ap.ne' da dη (actual_flat_cos_jet k _)
  have dr:HasDerivAt r s (x 0):=actual_conformal_velocity ap.ne' da dη (actual_flat_sin_jet k _)
  have Y:=true_positive_combination_jet dq dr
  change positiveKGNorm a x (fun t=>positiveCombination (q t) (r t))=1
  unfold positiveKGNorm
  rw [Y.deriv,actual_positive_combination_norm]
  have N:=actual_normalized_FRW_pair kp ap da dη
  change actualTimeSymplectic a x q r=1 at N
  unfold actualTimeSymplectic at N
  rw [dq.deriv,dr.deriv] at N
  exact_mod_cast N

theorem actual_positive_frequency_formula {a η:ℝ→ℝ}{k t:ℝ}(kp:0<k)(an:a t≠0):
    positiveTimeMode a η k t=Complex.exp (-Complex.I*(k*η t:ℝ))/(a t:ℂ)/(Real.sqrt (2*k):ℂ):=by
  have n:((Real.sqrt k:ℝ):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.mpr kp).ne'
  have m:((Real.sqrt 2:ℝ):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.mpr (show (0:ℝ)<2 by norm_num)).ne'
  have A:(a t:ℂ)≠0:=by exact_mod_cast an
  have sq:((Real.sqrt (2*k):ℝ):ℂ)=((Real.sqrt 2:ℝ):ℂ)*((Real.sqrt k:ℝ):ℂ):=by
    rw [Real.sqrt_mul (by norm_num)]
    push_cast
    ring
  unfold positiveTimeMode positiveCombination conformalMode flatCos flatSin
  rw [sq,show -Complex.I*(k*η t:ℝ)=(-(k*η t):ℝ)*Complex.I by push_cast;ring,
    Complex.exp_mul_I]
  simp only [←Complex.ofReal_cos,←Complex.ofReal_sin,Real.cos_neg,Real.sin_neg]
  push_cast
  field_simp [n,m,A] <;>ring <;>simp

#print axioms true_positive_combination_jet
#print axioms actual_positive_KG_unit
#print axioms actual_positive_frequency_formula
end AdS5CFT4.Gauge.FLRW
