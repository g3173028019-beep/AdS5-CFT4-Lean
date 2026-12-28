import AdS5CFT4.Gauge.ChemicalCartanWave
/-! Actual polar norm and kinetic/charge quadratic forms of the
previous Weyl-invariant compact-annulus test waves. Angular
measure is dθ/(2π), a harmless normalization of the flat
r dr dθ inner product; the radial scale and all derivative
contributions are measured independently. -/
noncomputable section
namespace AdS5CFT4.Gauge.ChemicalCartan
open Real Complex Filter Set MeasureTheory
open scoped Interval Topology ComplexConjugate
def avg(f:ℝ→ℝ):ℝ:=1/(2*π)*∫θ in (0:ℝ)..2*π,f θ
theorem actual_avg_const(c:ℝ):avg (fun _=>c)=c:=by
  unfold avg
  rw [intervalIntegral.integral_const]
  simp only [sub_zero,smul_eq_mul]
  field_simp [Real.pi_ne_zero] <;>ring
theorem actual_wave_norm(R:ℝ)(n:ℤ)(r θ:ℝ):‖wave R n r θ‖^2=(radialAmp R r)^2:=by
  unfold wave
  rw [norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]
theorem actual_radial_norm(R:ℝ)(n:ℤ)(r θ:ℝ):‖waveR R n r θ‖^2=(radialAmpD R r)^2:=by
  unfold waveR
  rw [norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]
theorem actual_angular_norm(R:ℝ)(n:ℤ)(r θ:ℝ):‖waveθ R n r θ‖^2=(n:ℝ)^2*(radialAmp R r)^2:=by
  unfold waveθ
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul,mul_pow,actual_wave_norm]
  have E:((n:ℂ))=((n:ℝ):ℂ):=by push_cast;rfl
  rw [E,Complex.norm_real,Real.norm_eq_abs,sq_abs]
theorem actual_charge_density(R:ℝ)(n:ℤ)(r θ:ℝ):
    (conj (wave R n r θ)*(-I*waveθ R n r θ)).re=(n:ℝ)*(radialAmp R r)^2:=by
  have E:-I*waveθ R n r θ=(n:ℂ)*wave R n r θ:=by
    unfold waveθ
    rw [←mul_assoc,←mul_assoc,neg_mul,I_mul_I,neg_neg,one_mul]
  rw [E,←actual_wave_norm R n r θ,←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im] <;>ring

def stateNorm(R:ℝ)(n:ℤ):ℝ:=∫r in R..2*R,r*avg (fun θ=>‖wave R n r θ‖^2)
def radialEnergy(R:ℝ)(n:ℤ):ℝ:=∫r in R..2*R,r*avg (fun θ=>‖waveR R n r θ‖^2)
def angularEnergy(R:ℝ)(n:ℤ):ℝ:=∫r in R..2*R,avg (fun θ=>‖waveθ R n r θ‖^2)/r
def charge(R:ℝ)(n:ℤ):ℝ:=∫r in R..2*R,r*avg (fun θ=>(conj (wave R n r θ)*(-I*waveθ R n r θ)).re)

theorem actual_scaled_integral {R:ℝ}(hR:0<R)(f:ℝ→ℝ):
    (∫r in R..2*R,f (r/R))=R*(∫t in (1:ℝ)..2,f t):=by
  rw [intervalIntegral.integral_comp_div f hR.ne',div_self hR.ne',
      show 2*R/R=2 by field_simp [hR.ne'],smul_eq_mul]

theorem actual_norm_normalized {R:ℝ}(hR:0<R)(n:ℤ):stateNorm R n=1:=by
  have A:0<normMoment:=actual_norm_pos
  unfold stateNorm
  have E:∀r,avg (fun θ=>‖wave R n r θ‖^2)=radialAmp R r^2:=by
    intro r;simp_rw [actual_wave_norm];exact actual_avg_const _
  simp_rw [E]
  have H(r:ℝ):r*radialAmp R r^2=(1/(R*normMoment))*((r/R)*bump (r/R)^2):=by
    unfold radialAmp
    field_simp [hR.ne',(sqrt_pos.mpr A).ne',A.ne']
    rw [sq_sqrt A.le] <;>ring
  simp_rw [H]
  rw [intervalIntegral.integral_const_mul,
    actual_scaled_integral hR (fun t=>t*bump t^2)]
  rw [←normMoment]
  field_simp [hR.ne',A.ne']

theorem actual_measured_radial {R:ℝ}(hR:0<R)(n:ℤ):
    radialEnergy R n=radialMoment/(R^2*normMoment):=by
  have A:0<normMoment:=actual_norm_pos
  unfold radialEnergy
  have E:∀r,avg (fun θ=>‖waveR R n r θ‖^2)=radialAmpD R r^2:=by
    intro r;simp_rw [actual_radial_norm];exact actual_avg_const _
  simp_rw [E]
  have H(r:ℝ):r*radialAmpD R r^2=(1/(R^3*normMoment))*((r/R)*bumpD (r/R)^2):=by
    unfold radialAmpD
    field_simp [hR.ne',(sqrt_pos.mpr A).ne',A.ne']
    rw [sq_sqrt A.le] <;>ring
  simp_rw [H]
  rw [intervalIntegral.integral_const_mul,actual_scaled_integral hR (fun t=>t*bumpD t^2)]
  rw [←radialMoment]
  field_simp [hR.ne',A.ne']

theorem actual_measured_angular {R:ℝ}(hR:0<R)(n:ℤ):
    angularEnergy R n=(n:ℝ)^2*angMoment/(R^2*normMoment):=by
  have A:0<normMoment:=actual_norm_pos
  unfold angularEnergy
  have E:∀r,avg (fun θ=>‖waveθ R n r θ‖^2)=(n:ℝ)^2*radialAmp R r^2:=by
    intro r;simp_rw [actual_angular_norm];exact actual_avg_const _
  simp_rw [E]
  have H(r:ℝ)(hr:R<r):(n:ℝ)^2*radialAmp R r^2/r=
    ((n:ℝ)^2/(R^3*normMoment))*(bump (r/R)^2/(r/R)):=by
    unfold radialAmp
    field_simp [hR.ne',(sqrt_pos.mpr A).ne',A.ne',(hR.trans hr).ne']
    rw [sq_sqrt A.le] <;>ring
  rw [intervalIntegral.integral_congr_Ioo_of_le (show R≤2*R by linarith)
    (g:=fun r=>((n:ℝ)^2/(R^3*normMoment))*(bump (r/R)^2/(r/R))) (fun r hr=>H r hr.1),
    intervalIntegral.integral_const_mul,actual_scaled_integral hR (fun t=>bump t^2/t)]
  rw [←angMoment]
  field_simp [hR.ne',A.ne'] <;>ring

theorem actual_charge_quantized {R:ℝ}(hR:0<R)(n:ℤ):charge R n=(n:ℝ):=by
  unfold charge
  have E:∀r,avg (fun θ=>(conj (wave R n r θ)*(-I*waveθ R n r θ)).re)=(n:ℝ)*avg (fun θ=>‖wave R n r θ‖^2):=by
    intro r;simp_rw [actual_charge_density,actual_wave_norm]
    rw [actual_avg_const,actual_avg_const]
  simp_rw [E,show ∀r a:ℝ,r*((n:ℝ)*a)=(n:ℝ)*(r*a) by intro r a;ring]
  rw [intervalIntegral.integral_const_mul,←stateNorm,actual_norm_normalized hR,mul_one]
#print axioms actual_charge_density
#print axioms actual_norm_normalized
#print axioms actual_measured_radial
#print axioms actual_measured_angular
#print axioms actual_charge_quantized
end AdS5CFT4.Gauge.ChemicalCartan
