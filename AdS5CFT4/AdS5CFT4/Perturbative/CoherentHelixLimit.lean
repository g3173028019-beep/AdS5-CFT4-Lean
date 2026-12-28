import AdS5CFT4.Perturbative.CoherentHelixPolynomial
import AdS5CFT4.Perturbative.SharedSlope
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
/-! # The actual finite XXX transfer symbol has a thermodynamic spectral limit
The matrix product has O(L) factors, so entrywise convergence of a single
factor is not enough. Derive both eigenvalue powers via the logarithmic
limit after establishing the real sine/cosine slopes of the actual roots. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HelicalTransfer
open Filter Set Real Complex CircularCurve
open scoped Topology
set_option backward.isDefEq.respectTransparency false
def energy (a d:ℝ):ℝ:=Real.sqrt (a^2+d^2)
theorem mid_slope (a d:ℝ):Tendsto (fun h=>(mid (a*h) (d*h)-1)/h) (𝓝[>]0) (𝓝 0):=by
  apply SharedSlope.slope_pos
  · simpa [mid] using ((((hasDerivAt_id' (0:ℝ)).const_mul a).cos.mul ((hasDerivAt_id' (0:ℝ)).const_mul d).cos).sub_const 1)
  · simp [mid]
theorem gap_slope (a d:ℝ):Tendsto (fun h=>gap (a*h) (d*h)/h) (𝓝[>]0) (𝓝 (energy a d)):=by
  have S (c:ℝ):Tendsto (fun h=>Real.sin (c*h)/h) (𝓝[>]0) (𝓝 c):=by
    apply SharedSlope.slope_pos
    · simpa using ((hasDerivAt_id' (0:ℝ)).const_mul c).sin
    · simp
  have C:Tendsto (fun h=>Real.cos (a*h)) (𝓝[>]0) (𝓝 1):=by
    have A:Continuous (fun h:ℝ=>Real.cos (a*h)):=by fun_prop
    simpa using (A.continuousAt (x:=0)).continuousWithinAt (s:=Ioi 0) |>.tendsto
  have L:=(((S a).pow 2).add ((C.pow 2).mul ((S d).pow 2))).sqrt
  simp only [one_pow,one_mul] at L;apply L.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with x hx
  have X:0<x:=hx
  have N:0≤gap (a*x) (d*x)/x:=div_nonneg (Real.sqrt_nonneg _) X.le
  rw [←Real.sqrt_sq N];congr 1
  simp only [div_pow,gap_sq,gap_identity];field_simp <;>ring
theorem root_slope (a d s:ℝ):
    Tendsto (fun h:ℝ=>(e (a*h) (d*h) s-1)/(h:ℂ)) (𝓝[>]0) (𝓝 (I*s*energy a d)):=by
  have Q:=((mid_slope a d).ofReal).add (((gap_slope a d).ofReal).const_mul (I*(s:ℂ)))
  simpa [e,Complex.ofReal_div,Complex.ofReal_zero,Complex.ofReal_sub,add_div,mul_div_assoc,sub_div,
    add_sub_right_comm,add_sub_assoc] using Q
theorem pow_lim (a d s:ℝ):
    Tendsto (fun n:ℕ=>e (a/n) (d/n) s^n) atTop (𝓝 (Complex.exp (I*s*energy a d))):=by
  have H:Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝[>]0):=tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  have Q:=Complex.tendsto_one_add_pow_exp_of_tendsto (g:=fun n=>e (a/n) (d/n) s-1)
    (by simpa [Function.comp_def,div_eq_mul_inv,Complex.ofReal_inv,mul_comm] using (root_slope a d s).comp H)
  simpa only [add_sub_cancel_left,add_sub_cancel] using Q
theorem continuum {a:ℝ} (A:0<a) (m:ℤ):
    Tendsto (fun n:ℕ=>expectation (a/n) (2*π*m/n) n) atTop
      (𝓝 ((2:ℂ)*Real.cos (energy a (2*π*m)))):=by
  let d:ℝ:=2*π*m;have Q:=(pow_lim a d 1).add (pow_lim a d (-1))
  have E (w:ℝ):Complex.exp (I*(1:ℂ)*w)+Complex.exp (I*(-1:ℂ)*w)=2*(Real.cos w:ℂ):=by
    rw [show I*(1:ℂ)*w=(w:ℂ)*I by ring,show I*(-1:ℂ)*w=((-w:ℝ):ℂ)*I by push_cast;ring]
    simp only [Complex.exp_mul_I,←Complex.ofReal_sin,←Complex.ofReal_cos,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg];ring
  simp only [Complex.ofReal_one,Complex.ofReal_neg] at Q;rw [E] at Q;apply Q.congr'
  have T:Tendsto (fun n:ℕ=>a/(n:ℝ)) atTop (𝓝 0):=by simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul a
  filter_upwards [eventually_gt_atTop 0,T.eventually_lt_const Real.pi_pos] with n N hh
  have V:scale (a/n)≠0:=by
    unfold scale;apply mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi (by positivity) hh).ne'
  exact (actual_weak (a/n) n N.ne' m V).symm
end AdS5CFT4.Perturbative.HelicalTransfer
#print axioms AdS5CFT4.Perturbative.HelicalTransfer.continuum
