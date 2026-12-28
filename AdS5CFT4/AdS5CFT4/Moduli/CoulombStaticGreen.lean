import AdS5CFT4.Protected.ScalarKLSpatialGaussian
import AdS5CFT4.Moduli.LightlikeSubordination
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
/-! Actual ordered Schwinger/Fourier static massless Green function
with physics (2π)^−3 convention. Momentum is integrated at positive
proper time first; no unsupported Fubini of an unregulated Fourier
integral is used. -/
noncomputable section
namespace AdS5CFT4.Moduli.StaticForce
open Real Set MeasureTheory
open AdS5CFT4.Protected.ScalarKL

theorem proper_mode_inverse {k2:ℝ}(h:0<k2):
    (∫t in Ioi (0:ℝ),exp (-k2*t))=1/k2:=by
  rw [integral_exp_mul_Ioi (neg_neg_of_pos h)]
  simp

def staticHeat(x:P3)(t:ℝ):ℝ:=
  (∫ p:P3,spatialOsc t x p).re/(2*π)^3

def staticGreen(x:P3):ℝ:=∫ t in Ioi (0:ℝ),staticHeat x t

theorem staticHeat_exact(x:P3){t:ℝ}(tp:0<t):
    staticHeat x t=(π^(3/2:ℝ)/(2*π)^3)*
      (t^(-(3/2):ℝ)*exp (-‖x‖^2/(4*t))):=by
  rw [staticHeat,spatial_gaussian t tp,Complex.ofReal_re,
    Real.div_rpow pi_pos.le tp.le,Real.rpow_neg tp.le]
  ring

theorem inverse_proper_time {r:ℝ}(rp:0<r):
    (∫ t in Ioi (0:ℝ),t^(-(3/2):ℝ)*exp (-r^2/(4*t)))=
      ∫ u in Ioi (0:ℝ),u^((1/2:ℝ)-1)*exp (-(r^2/4)*u):=by
  let flip:=fun x:ℝ=>1/x
  have im:flip '' Ioi 0=Ioi 0:=by
    ext y;constructor
    · rintro ⟨x,hx,rfl⟩;exact mem_Ioi.mpr (one_div_pos.mpr hx.out)
    · intro hy;exact ⟨1/y,mem_Ioi.mpr (one_div_pos.mpr hy.out),by simp [flip]⟩
  have inj:InjOn flip (Ioi 0):=by
    intro x hx y hy e
    simpa [flip] using congrArg flip e
  have df(x:ℝ)(hx:x∈Ioi (0:ℝ)):
      HasDerivWithinAt flip (-1/x^2) (Ioi 0) x:=by
    apply HasDerivAt.hasDerivWithinAt
    apply ((hasDerivAt_const x (1:ℝ)).fun_div (hasDerivAt_id x) hx.out.ne').congr_deriv
    simp
  have E:=integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi df inj
    (fun t:ℝ=>t^(-(3/2):ℝ)*exp (-r^2/(4*t)))
  rw [im] at E
  rw [E]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u up
  have U:0<u:=up
  simp only [smul_eq_mul,flip,one_div]
  rw [abs_div,abs_neg,abs_one,abs_of_nonneg (sq_nonneg u),Real.rpow_neg_eq_inv_rpow,
    inv_inv]
  have A:u^((1/2:ℝ)-1)=u^(3/2:ℝ)/u^2:=by
    rw [←Real.rpow_natCast u 2,←Real.rpow_sub U]
    congr 1;ring
  simp only [one_div] at A
  rw [A]
  have ex: -r^2/(4*u⁻¹)= -(r^2/4)*u:=by field_simp <;>ring
  rw [ex];ring

theorem staticGreen_exact {x:P3}(xn:x≠0):
    staticGreen x=1/(4*π*‖x‖):=by
  have rp:0<‖x‖:=norm_pos_iff.mpr xn
  unfold staticGreen
  calc
    _=∫t in Ioi (0:ℝ),(π^(3/2:ℝ)/(2*π)^3)*
          (t^(-(3/2):ℝ)*exp (-‖x‖^2/(4*t))):=by
      apply setIntegral_congr_fun measurableSet_Ioi;intro t ht
      exact staticHeat_exact x ht
    _=(π^(3/2:ℝ)/(2*π)^3)*
          ((1/(‖x‖^2/4))^(1/2:ℝ)*Real.Gamma (1/2)):=by
      rw [integral_const_mul,inverse_proper_time rp]
      congr 1
      simpa only [neg_mul] using Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=1/2)
        (r:=‖x‖^2/4) (by norm_num) (by positivity)
    _=_:=by
      rw [Gamma_one_half_eq,Real.div_rpow (by norm_num) (by positivity),Real.one_rpow,←sqrt_eq_rpow,sqrt_div (sq_nonneg ‖x‖),sqrt_sq rp.le,
        show sqrt (4:ℝ)=2 by norm_num,show (3/2:ℝ)=1+1/2 by norm_num,
        rpow_add pi_pos,rpow_one,←sqrt_eq_rpow]
      have P:π*sqrt π*(1/(‖x‖/2)*sqrt π)=2*π^2/‖x‖:=by
        calc
          _=π*(sqrt π)^2*(1/(‖x‖/2)):=by ring
          _=_:=by rw [sq_sqrt pi_pos.le];ring
      calc
        _=(π*sqrt π*(1/(‖x‖/2)*sqrt π))/(2*π)^3:=by ring
        _=_:=by rw [P];field_simp;ring

theorem staticGreen_integrable {x:P3}(xn:x≠0):
    IntegrableOn (staticHeat x) (Ioi 0):=by
  by_contra H
  have E:=staticGreen_exact xn
  rw [staticGreen,integral_undef H] at E
  have P:0<1/(4*π*‖x‖):=by positivity
  linarith

#print axioms proper_mode_inverse
#print axioms staticGreen_exact
#print axioms staticGreen_integrable
end AdS5CFT4.Moduli.StaticForce
