import AdS5CFT4.Localization.WilsonBoundaryContinuation
/-! Uniform weak-coupling bounds from the actual hyperbolic
circle weight, with no pointwise-only expansion assumption.
These control all mirror charges simultaneously, including the
conditionally convergent zero-length signed series. -/
noncomputable section
open Complex Real Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.BoundaryDressing
open CurvatureContour (z w)
open SchurGas (circle)

lemma sinhc_le_cosh(v:ℝ):BoundaryFlavor.sinhc v≤Real.cosh v:=by
  rw [←BoundaryFlavor.sinhc_abs,←Real.cosh_abs]
  by_cases V:v=0
  · simp [V,BoundaryFlavor.sinhc_zero]
  · have A:=abs_pos.mpr V
    obtain ⟨c,C,E⟩:=exists_deriv_eq_slope Real.sinh A Real.continuous_sinh.continuousOn Real.differentiable_sinh.differentiableOn
    have H:Real.cosh c=BoundaryFlavor.sinhc |v|:=by simpa [Real.deriv_sinh,Real.sinh_zero,sub_zero,BoundaryFlavor.sinhc,A.ne'] using E
    rw [←H]
    exact Real.cosh_le_cosh.mpr (by rw [abs_of_pos C.1,abs_abs];exact C.2.le)

lemma L_quad(g t:ℝ):‖L g t‖≤8*π^2*g^2:=by
  rw [L,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (log_nonneg _ _),logReal]
  have E:=Real.log_le_log (BoundaryFlavor.sinhc_pos (2*π*g*(w t).re))
    ((sinhc_le_cosh _).trans (Real.cosh_le_exp_half_sq _))
  rw [Real.log_exp] at E
  apply E.trans
  have A:|(w t).re|≤2:=(Complex.abs_re_le_norm _).trans (w_norm _)
  have B:(w t).re^2≤4:=by
    have H:=pow_le_pow_left₀ (abs_nonneg _) A 2
    norm_num [sq_abs] at H
    exact H
  calc
    _=2*π^2*g^2*(w t).re^2:=by ring
    _≤2*π^2*g^2*4:=mul_le_mul_of_nonneg_left B (by positivity)
    _=8*π^2*g^2:=by ring

lemma circle_bound {f:ℝ→ℂ}{C:ℝ}(B:∀t,‖f t‖≤C):‖∫t,f t ∂circle‖≤C:=by
  unfold SchurGas.circle
  rw [←intervalIntegral.integral_of_le zero_le_one]
  have H:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1) (fun t _=>B t)
  simpa using H

lemma mean_quad(g:ℝ):‖mean g‖≤8*π^2*g^2:=circle_bound (L_quad g)

lemma P_quad(g:ℝ){x:ℂ}(X:1<‖x‖):‖P g x‖≤8*π^2*g^2/(‖x‖-1):=by
  apply circle_bound
  intro t
  unfold density
  rw [norm_mul,norm_div,z_norm,one_div,←div_eq_inv_mul]
  have A:0<‖x‖-1:=sub_pos.mpr X
  have E:‖x‖-1≤‖x-z t‖:=by simpa [abs_of_pos A] using denominator_bound x t
  exact (div_le_div_of_nonneg_right (L_quad _ _) (A.trans_le E).le).trans
    (div_le_div_of_nonneg_left (by positivity) A E)

lemma Y_lower{g a:ℝ}(G:0<g)(A:0<a):a/(2*g)≤Y g a:=by
  unfold Y
  have H:a/(2*g)≤Real.sqrt (4+(a/(2*g))^2):=by
    rw [Real.le_sqrt (by positivity)] <;> nlinarith
  linarith

lemma P_mirror_bound{g:ℝ}(G:0<g)(T:g≤1/20)(a:ℕ)(A:0<a):
    ‖P g (mirrorPlus g a 0)‖≤32*π^2*g^3/a:=by
  have A':0<(a:ℝ):=by exact_mod_cast A
  have A1:1≤(a:ℝ):=by exact_mod_cast A
  apply (P_quad g (plus_norm_gt G A')).trans
  rw [mirrorPlus_norm,abs_of_pos (Y_pos G A')]
  have H:a/(4*g)≤Y g a-1:=by
    have J:=Y_lower G A'
    have K:1≤(a:ℝ)/(4*g):=(le_div_iff₀ (by positivity)).mpr (by nlinarith)
    have L:(a:ℝ)/(2*g)=2*(a/(4*g)):=by ring
    rw [L] at J
    linarith
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity) H).trans
  field_simp [G.ne',A'.ne']
  <;> ring <;> norm_num

def relativeF(g:ℝ)(a:ℕ):ℝ:=Real.exp (2*(P g (mirrorPlus g a 0)).re)
def commonF(g:ℝ):ℝ:=Real.exp (mean g).re

lemma relativeF_error{g:ℝ}(G:0<g)(T:g≤1/20)(a:ℕ)(A:0<a):
    |relativeF g a-1|≤128*π^2*g^3/a:=by
  have A':0<(a:ℝ):=by exact_mod_cast A
  have A1:1≤(a:ℝ):=by exact_mod_cast A
  have B:= (Complex.abs_re_le_norm (P g (mirrorPlus g a 0))).trans (P_mirror_bound G T a A)
  have H:|2*(P g (mirrorPlus g a 0)).re|≤64*π^2*g^3/a:=by
    rw [abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
    calc
      _≤2*(32*π^2*g^3/a):=mul_le_mul_of_nonneg_left B (by norm_num)
      _=_:=by ring
  have J:64*π^2*g^3/a≤1:=by
    apply (div_le_iff₀ A').mpr
    have P:π^2≤16:=by nlinarith [Real.pi_pos,Real.pi_lt_four]
    have G3:g^3≤(1/20:ℝ)^3:=pow_le_pow_left₀ G.le T _
    calc
      _≤64*16*(1/20:ℝ)^3:=by gcongr
      _≤(1:ℝ)*a:=by simpa using (show (64:ℝ)*16*(1/20)^3≤a by norm_num;linarith)
  apply (Real.abs_exp_sub_one_le (H.trans J)).trans
  calc
    _≤2*(64*π^2*g^3/a):=mul_le_mul_of_nonneg_left H (by norm_num)
    _=_:=by ring

lemma commonF_limit:Tendsto commonF (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have T:Tendsto (fun g:ℝ=>(mean g).re) (𝓝[>] 0) (𝓝 0):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have H:Tendsto (fun g:ℝ=>8*π^2*g^2) (𝓝[>] 0) (𝓝 0):=by
      have C:Continuous (fun g:ℝ=>8*π^2*g^2):=by fun_prop
      simpa using (C.continuousAt.tendsto (x:=0)).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun g=>norm_nonneg _) ?_
    intro g
    change ‖(mean g).re-0‖≤8*π^2*g^2
    rw [sub_zero,Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (mean_quad g)
  unfold commonF
  simpa only [Function.comp_def,Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp T

#print axioms relativeF_error
#print axioms commonF_limit
end AdS5CFT4.Localization.BoundaryDressing
