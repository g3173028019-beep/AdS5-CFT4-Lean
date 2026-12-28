import AdS5CFT4.Gauge.ROpticalCoefficients
import Mathlib.Analysis.Analytic.OfScalars
/-! Genuine convergent Gauss solution of the lightlike equation.
At real positive frequency the parameters have nonzero imaginary part,
so the actual recursive coefficients never vanish. Their modulus ratio
and both weighted derivative ratios approach one, giving the unit
analytic disk via Mathlib's ratio theorem. Reuse earlier generic power
series names, not the special optical c=1+a+b Gauss endpoint. -/
noncomputable section
namespace AdS5CFT4.Gauge.Lightcone
open Complex Filter FormalMultilinearSeries Metric
open AdS5CFT4.Gauge.ROptics.Source (wave derivC)
open scoped Topology ENNReal

def a(w:ℝ):ℂ:=1-(1+I)*(w:ℂ)/2
def b(w:ℝ):ℂ:= -(1+I)*(w:ℂ)/2
def c(w:ℝ):ℂ:=1-I*(w:ℂ)
def ratio(w:ℝ)(n:ℕ):ℂ:=((a w+n)/(c w+n))*((b w+n)/(1+n))
def coeff(w:ℝ):ℕ→ℂ
  | 0=>1
  | n+1=>ratio w n*coeff w n

theorem parameter_nonzero {w:ℝ}(wp:0<w)(n:ℕ):
    a w+n≠0 ∧ b w+n≠0 ∧ c w+n≠0:=by
  constructor
  · intro h
    have E:=congrArg Complex.im h
    norm_num [a,Complex.mul_im,Complex.div_im] at E
    linarith
  constructor
  · intro h
    have E:=congrArg Complex.im h
    norm_num [b,Complex.mul_im,Complex.div_im] at E
    linarith
  · intro h
    have E:=congrArg Complex.im h
    norm_num [c,Complex.mul_im] at E
    linarith

theorem coeff_nonzero {w:ℝ}(wp:0<w)(n:ℕ):coeff w n≠0:=by
  induction n with
  | zero=>simp [coeff]
  | succ n ih=>
    obtain ⟨A,B,C⟩:=parameter_nonzero wp n
    unfold coeff ratio
    exact mul_ne_zero (mul_ne_zero (div_ne_zero A C)
      (div_ne_zero B (by exact_mod_cast (show 1+n≠0 by omega)))) ih

theorem ratio_limit(w:ℝ):Tendsto (ratio w) atTop (𝓝 1):=by
  have A:Tendsto (fun n:ℕ=>(a w+(n:ℂ))/(c w+(n:ℂ))) atTop (𝓝 1):=by
    simpa only [one_mul,div_one] using (tendsto_add_mul_div_add_mul_atTop_nhds (a w) (c w) (1:ℂ) (d:=1) one_ne_zero)
  have B:Tendsto (fun n:ℕ=>(b w+(n:ℂ))/(1+(n:ℂ))) atTop (𝓝 1):=by
    simpa only [one_mul,div_one] using (tendsto_add_mul_div_add_mul_atTop_nhds (b w) (1:ℂ) (1:ℂ) (d:=1) one_ne_zero)
  change Tendsto (fun n:ℕ=>(a w+n)/(c w+n)*((b w+n)/(1+n))) atTop (𝓝 1)
  simpa only [mul_one] using A.mul B

def ratioNorm(g:ℕ→ℂ)(n:ℕ):ℝ:=‖g (n+1)‖/‖g n‖
theorem coeff_ratio {w:ℝ}(wp:0<w):Tendsto (ratioNorm (coeff w)) atTop (𝓝 1):=by
  have E:ratioNorm (coeff w)=fun n=>‖ratio w n‖:=by
    funext n;rw [ratioNorm,coeff]
    rw [norm_mul,mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (coeff_nonzero wp n))]
  rw [E];simpa using (ratio_limit w).norm

theorem derivative_nonzero {g:ℕ→ℂ}(nz:∀n,g n≠0)(n:ℕ):derivC g n≠0:=
  mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n) (nz (n+1))

theorem derivative_ratio {g:ℕ→ℂ}(nz:∀n,g n≠0)(H:Tendsto (ratioNorm g) atTop (𝓝 1)):
    Tendsto (ratioNorm (derivC g)) atTop (𝓝 1):=by
  have E:ratioNorm (derivC g)=fun n:ℕ=>((n:ℝ)+2)/((n:ℝ)+1)*ratioNorm g (n+1):=by
    funext n
    unfold ratioNorm derivC
    simp only [norm_mul,Nat.cast_add,Nat.cast_one,←Complex.ofReal_natCast,←Complex.ofReal_one,
      ←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0≤(n:ℝ)+1 by positivity),
      abs_of_nonneg (show 0≤(n:ℝ)+1+1 by positivity)]
    rw [div_mul_div_comm]
    ring
  rw [E]
  have A:Tendsto (fun n:ℕ=>((n:ℝ)+2)/((n:ℝ)+1)) atTop (𝓝 1):=by
    simpa [add_comm,one_mul] using
      (tendsto_add_mul_div_add_mul_atTop_nhds (2:ℝ) (1:ℝ) 1 (d:=1) one_ne_zero)
  have B:Tendsto (fun n:ℕ=>ratioNorm g (n+1)) atTop (𝓝 1):=(tendsto_add_atTop_iff_nat 1).mpr H
  simpa using A.mul B

theorem unit_radius {g:ℕ→ℂ}(H:Tendsto (ratioNorm g) atTop (𝓝 1)):
    (ofScalars ℂ g).radius=1:=by
  have R:=ofScalars_radius_eq_inv_of_tendsto ℂ g (r:=1) one_ne_zero
    (show Tendsto (fun n=>‖g n.succ‖/‖g n‖) atTop (𝓝 (1:ℝ)) by exact H)
  simpa using R

theorem coeff_radii {w:ℝ}(wp:0<w):
    (ofScalars ℂ (coeff w)).radius=1 ∧
    (ofScalars ℂ (derivC (coeff w))).radius=1 ∧
    (ofScalars ℂ (derivC (derivC (coeff w)))).radius=1:=by
  have H:=coeff_ratio wp
  have D:=derivative_ratio (coeff_nonzero wp) H
  exact ⟨unit_radius H,unit_radius D,unit_radius (derivative_ratio (derivative_nonzero (coeff_nonzero wp)) D)⟩

theorem inside_disk {z:ℂ}(hz:‖z‖<1):‖z‖ₑ<1:=by
  rw [←ofReal_norm,←ENNReal.ofReal_one]
  exact ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨hz,by norm_num⟩

theorem wave_sums {g:ℕ→ℂ}(H:(ofScalars ℂ g).radius=1){z:ℂ}(hz:‖z‖<1):
    Summable (fun n=>g n*z^n):=by
  have hd:‖z‖ₑ<(ofScalars ℂ g).radius:=by rw [H];exact inside_disk hz
  have Q:=(ofScalars ℂ g).summable (x:=z) (mem_eball_zero_iff.mpr hd)
  simpa only [ofScalars_apply_eq,smul_eq_mul] using Q

theorem wave_jet {g:ℕ→ℂ}(H:(ofScalars ℂ g).radius=1){z:ℂ}(hz:‖z‖<1):
    HasDerivAt (wave g) (wave (derivC g) z) z:=by
  have hd:‖z‖ₑ<(ofScalars ℂ g).radius:=by rw [H];exact inside_disk hz
  have d:=(ofScalars ℂ g).hasDerivAt_sum (x:=z) hd
  have eq:(ofScalars ℂ g).sum=wave g:=by funext z;exact ofScalars_sum_eq g z
  rw [eq] at d;apply d.congr_deriv;unfold wave
  apply tsum_congr;intro n;simp [coeff_ofScalars,derivC,nsmul_eq_mul,smul_eq_mul];ring

#print axioms coeff_radii
#print axioms wave_jet
end AdS5CFT4.Gauge.Lightcone
