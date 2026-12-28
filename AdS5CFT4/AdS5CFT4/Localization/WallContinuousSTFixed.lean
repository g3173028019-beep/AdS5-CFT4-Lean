import AdS5CFT4.Localization.WallContinuousShear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-! On the true elliptic fixed coupling τ=−1/2+i√3/2, three actual ST
integral insertions have a common rank-dependent scalar on every
radial protected state. This is the continuous Gaussian/Weyl sector in
the stated normalization, not the discrete center-wall Gaussian sum,
nor the full anomalous duality action on all sectors. -/
noncomputable section
open Real Complex
open scoped ComplexConjugate
namespace AdS5CFT4.Localization.WallRadial
open WallCartan WallObservable

def fixedWidth:ℂ:=Complex.exp ((π:ℂ)*I/6)
def fixedTau:ℂ:=I*fixedWidth

lemma fixed_re:fixedWidth.re=Real.sqrt 3/2:=by
  unfold fixedWidth
  rw [Complex.exp_re]
  have A:((π:ℂ)*I/6).re=0:=by norm_num [Complex.div_re,Complex.mul_re]
  have B:((π:ℂ)*I/6).im=π/6:=by norm_num [Complex.div_im,Complex.mul_im] <;> ring
  rw [A,B,Real.exp_zero,one_mul,Real.cos_pi_div_six]

lemma fixed_im:fixedWidth.im=1/2:=by
  unfold fixedWidth
  rw [Complex.exp_im]
  have A:((π:ℂ)*I/6).re=0:=by norm_num [Complex.div_re,Complex.mul_re]
  have B:((π:ℂ)*I/6).im=π/6:=by norm_num [Complex.div_im,Complex.mul_im] <;> ring
  rw [A,B,Real.exp_zero,one_mul,Real.sin_pi_div_six]

lemma tau_coords:fixedTau.re=-(1/2)∧fixedTau.im=Real.sqrt 3/2:=by
  unfold fixedTau
  simp [Complex.mul_re,Complex.mul_im,fixed_re,fixed_im]

lemma fixed_inv:(fixedWidth-I)⁻¹=fixedWidth:=by
  have A:fixedWidth*(fixedWidth-I)=1:=by
    apply Complex.ext
    · simp [Complex.mul_re,Complex.sub_re,Complex.sub_im,fixed_re,fixed_im]
      nlinarith [Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)]
    · simp [Complex.mul_im,Complex.sub_re,Complex.sub_im,fixed_re,fixed_im]
      ring
  exact (inv_eq_of_mul_eq_one_left A)

lemma fixed_pos:0<(fixedWidth-I).re:=by simp [fixed_re,Complex.sub_re] <;> positivity

lemma fixed_phase_cube:radialPhase (fixedWidth-I)^3=1:=by
  have A:conj (fixedWidth-I)=fixedWidth:=by
    apply Complex.ext <;>norm_num [fixed_re,fixed_im]
  unfold radialPhase
  rw [A,div_eq_mul_inv,fixed_inv]
  have B:(-(fixedWidth*fixedWidth))^3=-(fixedWidth^6):=by ring
  rw [show -fixedWidth*fixedWidth=-(fixedWidth*fixedWidth) by ring,B]
  have C:fixedWidth^6= -1:=by
    unfold fixedWidth
    rw [←Complex.exp_natCast_mul]
    rw [show ((6:ℕ):ℂ)*((π:ℂ)*I/6)=(π:ℂ)*I by push_cast;ring,Complex.exp_pi_mul_I]
  rw [C,neg_neg]

def fixedEigen(n k:ℕ):ℂ:=fixedWidth^(αc n)*(radialPhase (fixedWidth-I))^k

theorem fixed_ST{n:ℕ}(N:0<n)(k:ℕ)(m:C n)(M:Function.Injective (coord m)):
    ST (protectedHemisphere k fixedWidth) m=fixedEigen n k*protectedHemisphere k fixedWidth m:=by
  unfold ST
  rw [show T (protectedHemisphere (n:=n) k fixedWidth)=protectedHemisphere k (fixedWidth-I) from funext (packet_shear k fixedWidth)]
  rw [all_S N k fixed_pos m M,fixed_inv]
  rfl

theorem fixedEigen_cube(n k:ℕ):
    fixedEigen n k^3=Complex.exp ((π:ℂ)*I*(αc n)/2):=by
  unfold fixedEigen
  rw [mul_pow]
  have A:(radialPhase (fixedWidth-I)^k)^3=1:=by
    rw [←pow_mul,mul_comm k 3,pow_mul,fixed_phase_cube,one_pow]
  rw [A,mul_one]
  have B:fixedWidth≠0:=Complex.exp_ne_zero _
  rw [Complex.cpow_def_of_ne_zero B]
  have C:Complex.log fixedWidth=(π:ℂ)*I/6:=by
    unfold fixedWidth
    apply Complex.log_exp
    · have D:((π:ℂ)*I/6).im=π/6:=by norm_num [Complex.div_im,Complex.mul_im] <;> ring
      rw [D];linarith [Real.pi_pos]
    · have D:((π:ℂ)*I/6).im=π/6:=by norm_num [Complex.div_im,Complex.mul_im] <;> ring
      rw [D];linarith [Real.pi_pos]
  rw [C,←Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem actual_ST_cube{n:ℕ}(N:0<n)(k:ℕ)(m:C n)(M:Function.Injective (coord m)):
    (ST^[3]) (protectedHemisphere k fixedWidth) m=
      Complex.exp ((π:ℂ)*I*(αc n)/2)*protectedHemisphere k fixedWidth m:=by
  rw [ST_power_packet (fixed_ST N k) 3 m M,fixedEigen_cube]

#print axioms fixed_ST
#print axioms actual_ST_cube
end AdS5CFT4.Localization.WallRadial
