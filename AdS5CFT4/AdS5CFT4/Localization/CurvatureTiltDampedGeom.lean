import AdS5CFT4.Localization.CurvatureTiltDamped
import AdS5CFT4.Localization.CurvatureTiltConstant
/-! Exact Poisson denominator of the actual regulated tilted
kernel derivative. All r<1 series are absolutely convergent;
the displayed rational form is derived, not posited. -/
noncomputable section
open Complex Real Set Filter MeasureTheory
namespace AdS5CFT4.Localization.CurvatureTiltKernel

def den(r φ:ℝ):ℝ:=(1-r)^2+4*r*Real.sin φ^2
def geom(r φ:ℝ):ℂ:=2*I*(r:ℂ)*(Real.sin (2*φ):ℂ)/(den r φ:ℂ)
def slopeD(r u φ:ℝ):ℂ:=2*(Complex.exp ((2*φ*u:ℝ):ℂ)-1)*geom r φ

lemma den_pos {r:ℝ}(R:0≤r)(R1:r<1)(φ:ℝ):0<den r φ:=by
  unfold den
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr R1)) (by positivity)
lemma geom_ne {r:ℝ}(R:0≤r)(R1:r<1)(φ:ℝ):1-(r:ℂ)*q φ≠0:=by
  have N:‖(r:ℂ)*q φ‖<1:=by rw [norm_mul,q_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg R];exact R1
  intro H
  have K:=sub_eq_zero.mp H
  rw [←K,norm_one] at N
  exact (lt_irrefl _ N)
lemma q_pair(φ:ℝ):q φ*q (-φ)=1:=by
  unfold q
  rw [←Complex.exp_add]
  push_cast
  rw [show (2*↑φ:ℂ)*I+(2*(-↑φ))*I=0 by ring,Complex.exp_zero]
lemma q_symmetric(φ:ℝ):q φ+q (-φ)=2*(Real.cos (2*φ):ℂ):=by
  unfold q
  rw [Complex.exp_mul_I,Complex.exp_mul_I]
  simp only [←Complex.ofReal_cos,←Complex.ofReal_sin,show 2*(-φ)=-(2*φ) by ring,Real.cos_neg,Real.sin_neg]
  push_cast
  ring
lemma q_antisymmetric(φ:ℝ):q φ-q (-φ)=2*I*(Real.sin (2*φ):ℂ):=by
  unfold q
  rw [Complex.exp_mul_I,Complex.exp_mul_I]
  simp only [←Complex.ofReal_cos,←Complex.ofReal_sin,show 2*(-φ)=-(2*φ) by ring,Real.cos_neg,Real.sin_neg]
  push_cast
  ring
lemma den_factor(r φ:ℝ): (1-(r:ℂ)*q φ)*(1-(r:ℂ)*q (-φ))=(den r φ:ℂ):=by
  calc
    _=1-(r:ℂ)*(q φ+q (-φ))+(r:ℂ)^2*(q φ*q (-φ)):=by ring
    _=_:=by
      rw [q_symmetric,q_pair,Real.cos_two_mul]
      unfold den
      push_cast
      have H:((Real.sin φ:ℂ)^2+(Real.cos φ:ℂ)^2)=1:=by
        rw [←Complex.ofReal_pow,←Complex.ofReal_pow,←Complex.ofReal_add,Real.sin_sq_add_cos_sq,Complex.ofReal_one]
      simp only [Complex.ofReal_sin,Complex.ofReal_cos] at H
      linear_combination (-4*(r:ℂ))*H

lemma actual_geom_one {r:ℝ}(R:0≤r)(R1:r<1)(φ:ℝ):
    (∑'n:ℕ,(r:ℂ)^(n+1)*wave φ n)=(r:ℂ)*q φ/(1-(r:ℂ)*q φ):=by
  have N:‖(r:ℂ)*q φ‖<1:=by rw [norm_mul,q_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg R];exact R1
  simp_rw [wave_pow,←mul_pow,pow_succ]
  rw [tsum_mul_right,tsum_geometric_of_norm_lt_one N]
  ring

lemma geom_sum {r:ℝ}(R:0≤r)(R1:r<1)(φ:ℝ):
    Summable (fun n:ℕ=>(r:ℂ)^(n+1)*wave φ n):=by
  have N:‖(r:ℂ)*q φ‖<1:=by rw [norm_mul,q_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg R];exact R1
  simp_rw [wave_pow,←mul_pow]
  exact (summable_nat_add_iff 1).mpr (summable_geometric_of_norm_lt_one N)

theorem actual_geometry {r:ℝ}(R:0≤r)(R1:r<1)(φ:ℝ):
    (∑'n:ℕ,(r:ℂ)^(n+1)*(wave φ n-wave (-φ) n))=geom r φ:=by
  simp_rw [mul_sub]
  rw [(geom_sum R R1 φ).tsum_sub (geom_sum R R1 (-φ)),
    actual_geom_one R R1 φ,actual_geom_one R R1 (-φ)]
  unfold geom
  rw [←den_factor]
  field_simp [geom_ne R R1 φ,geom_ne R R1 (-φ)]
  have E:=q_antisymmetric φ
  simp only [mul_comm φ 2] 
  linear_combination (r:ℂ)*E

theorem actual_regulated_slope(r u φ:ℝ)(R:0≤r)(R1:r<1):
    HasDerivAt (dampedDiff r u) (slopeD r u φ) φ:=by
  unfold dampedDiff
  have A:=actual_damped_deriv r u φ R R1
  have B:=actual_damped_deriv r 0 φ R R1
  apply (A.sub B).congr_deriv
  have E(v:ℝ):(∑'n:ℕ,dampedSlope r v n φ)=
      2*Complex.exp ((2*φ*v:ℝ):ℂ)*geom r φ:=by
    unfold dampedSlope
    rw [←actual_geometry R R1 φ,←tsum_mul_left]
    apply tsum_congr
    intro n
    push_cast
    ring
  rw [E,E]
  unfold slopeD
  simp only [mul_zero,Complex.ofReal_zero,Complex.exp_zero]
  ring

lemma slope_cont(r u:ℝ)(R:0≤r)(R1:r<1):Continuous (slopeD r u):=by
  unfold slopeD geom
  have D:Continuous (fun φ:ℝ=>(den r φ:ℂ)):=by unfold den;fun_prop
  have G:Continuous (fun φ:ℝ=>2*I*(r:ℂ)*(Real.sin (2*φ):ℂ)/(den r φ:ℂ)):=by
    have N:Continuous (fun φ:ℝ=>2*I*(r:ℂ)*(Real.sin (2*φ):ℂ)):=by fun_prop
    exact N.div₀ D (fun φ=>Complex.ofReal_ne_zero.mpr (den_pos R R1 φ).ne')
  exact (show Continuous (fun φ:ℝ=>2*(Complex.exp ((2*φ*u:ℝ):ℂ)-1)) by fun_prop).mul G

attribute [local irreducible] slopeD dampedDiff

theorem actual_regulated_FTC(r u φ:ℝ)(R:0≤r)(R1:r<1):
    dampedDiff r u φ-dampedDiff r u 0=∫t in (0:ℝ)..φ,slopeD r u t:=by
  symm
  have H:∀t∈uIcc (0:ℝ) φ,HasDerivAt (dampedDiff r u) (slopeD r u t) t:=
    fun t _=>actual_regulated_slope r u t R R1
  have L:IntervalIntegrable (slopeD r u) volume 0 φ:=(slope_cont r u R R1).intervalIntegrable _ _
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt H L

#print axioms actual_geometry
#print axioms actual_regulated_FTC
end AdS5CFT4.Localization.CurvatureTiltKernel
