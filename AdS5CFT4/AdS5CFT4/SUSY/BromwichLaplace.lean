import AdS5CFT4.SUSY.BetaContourDecay

/-! # The positive-line propagator and its true Laplace integral
We use the Bromwich line Re α = 1. Integer moments may be evaluated
without appealing to complex contour deformations or assuming an inverse
Laplace dictionary: integration by parts takes place on the real half-line. -/
open Real Set Filter MeasureTheory
open scoped Topology FourierTransform
noncomputable section
namespace AdS5CFT4.SUSY.FlatLimit
open BetaContour

def rate (t:ℝ):ℂ:=1-freq t
def mon (z:ℂ)(n:ℕ)(x:ℝ):ℂ:=(x:ℂ)^n*Complex.exp (-z*x)
def f (n:ℕ)(x:ℝ):= if 0<x then mon 1 n x else 0

theorem rate_re (t:ℝ):(rate t).re=1:=by simp [rate,freq]
theorem rate_nz (t:ℝ):rate t≠0:=by intro h;have J:=rate_re t;rw [h,Complex.zero_re] at J;norm_num at J

theorem m_norm {z:ℂ}(Z:z.re=1)(n:ℕ){x:ℝ}(h:0≤x):
    ‖mon z n x‖=exp (-x)*x^n := by
  unfold mon;rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h,Complex.norm_exp]
  rw [Complex.mul_re,Complex.neg_re,Complex.ofReal_im,Complex.ofReal_re,Z];ring_nf

theorem m_int {z:ℂ}(Z:z.re=1)(n:ℕ):IntegrableOn (mon z n) (Ioi 0):=by
  have H:=Real.GammaIntegral_convergent (s:=(n:ℝ)+1) (by positivity)
  apply H.mono' (Continuous.aestronglyMeasurable (by unfold mon;fun_prop))
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with x hx
  rw [m_norm Z n (le_of_lt hx),add_sub_cancel_right,rpow_natCast]

theorem m_end {z:ℂ}(Z:z.re=1)(n:ℕ):Tendsto (mon z n) atTop (𝓝 0):=by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  rw [m_norm Z n hx,mul_comm]

theorem m_der (z:ℂ)(n:ℕ)(x:ℝ):HasDerivAt (mon z (n+1))
      ((n+1:ℂ)*mon z n x-z*mon z (n+1) x) x:=by
  have A:=((hasDerivAt_id (x:ℂ)).pow (n+1)).comp_ofReal
  have B:=(((hasDerivAt_id (x:ℂ)).const_mul (-z)).cexp).comp_ofReal
  unfold mon
  convert A.fun_mul B using 1 <;> simp [Nat.cast_succ,pow_succ] <;> ring

theorem laplace (t:ℝ)(n:ℕ): (∫x in Ioi (0:ℝ),mon (rate t) n x)=(n.factorial:ℂ)/(rate t)^(n+1):=by
  have Z:=rate_re t
  have N:=rate_nz t
  induction n with
  | zero=>unfold mon;simp only [pow_zero,one_mul,Nat.factorial_zero,Nat.cast_one,zero_add,pow_one]
          rw [integral_exp_mul_complex_Ioi (a:= -rate t) (by rw [Complex.neg_re,Z];norm_num) 0]
          simp
  | succ n ih=>
    have I:IntegrableOn (fun x:ℝ↦(n+1:ℂ)*mon (rate t) n x-rate t*mon (rate t) (n+1) x) (Ioi 0):=
      ((m_int Z n).const_mul _).sub ((m_int Z (n+1)).const_mul _)
    have H:=integral_Ioi_of_hasDerivAt_of_tendsto' (a:=(0:ℝ)) (fun x _↦m_der (rate t) n x) I (m_end Z (n+1))
    rw [integral_sub ((m_int Z n).const_mul _) ((m_int Z (n+1)).const_mul _),integral_const_mul,integral_const_mul,ih] at H
    rw [show mon (rate t) (n+1) 0=0 by simp [mon],sub_zero] at H
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ (rate t) (n+1)]
    field_simp [N] at H ⊢
    linear_combination -H

#print axioms laplace
end AdS5CFT4.SUSY.FlatLimit
