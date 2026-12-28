import AdS5CFT4.Moduli.FiniteMassRetardedNG
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! Actual finite-cutoff ingoing linear transverse wave. The
Lorentzian time convention is exp(−iωt), and exp(+iω(z−z_m))
travels down the straight string towards increasing z. -/
noncomputable section
namespace AdS5CFT4.Moduli.FiniteMassResponse
open Complex Real
open scoped ComplexConjugate

def phase(w:ℂ)(zm z:ℝ):ℂ:=exp (Complex.I*w*((z:ℂ)-zm))
def denominator(w:ℂ)(zm:ℝ):ℂ:=1-Complex.I*w*(zm:ℂ)
def retarded(w:ℂ)(zm z:ℝ):ℂ:=((1-Complex.I*w*(z:ℂ))*phase w zm z)/denominator w zm
def radialD(w:ℂ)(zm z:ℝ):ℂ:=w^2*(z:ℂ)*phase w zm z/denominator w zm
def radialDD(w:ℂ)(zm z:ℝ):ℂ:=w^2*(1+Complex.I*w*(z:ℂ))*phase w zm z/denominator w zm

theorem phase_jet(w:ℂ)(zm z:ℝ):
    HasDerivAt (phase w zm) (Complex.I*w*phase w zm z) z:=by
  have A:=(((hasDerivAt_id' z).ofReal_comp.sub_const (zm:ℂ)).const_mul (Complex.I*w)).cexp
  apply A.congr_deriv
  unfold phase
  try simp only [Complex.ofReal_one,mul_one]
  ring

theorem actual_retarded_jet(w:ℂ)(zm z:ℝ):HasDerivAt (retarded w zm) (radialD w zm z) z:=by
  have A:HasDerivAt (fun r:ℝ=>1-Complex.I*w*(r:ℂ)) (-Complex.I*w) z:=by
    convert (hasDerivAt_const z (1:ℂ)).sub ((hasDerivAt_id' z).ofReal_comp.const_mul (Complex.I*w)) using 1
    try simp only [Complex.ofReal_one,mul_one]
    ring
  apply ((A.mul (phase_jet w zm z)).div_const (denominator w zm)).congr_deriv
  unfold radialD
  ring_nf
  rw [Complex.I_sq]
  try simp only [Complex.ofReal_one,mul_one]
  ring

theorem actual_retarded_jet2(w:ℂ)(zm z:ℝ):HasDerivAt (radialD w zm) (radialDD w zm z) z:=by
  have A:=((hasDerivAt_id' z).ofReal_comp.const_mul (w^2)).mul (phase_jet w zm z)
  apply (A.div_const (denominator w zm)).congr_deriv
  unfold radialDD
  try simp only [Complex.ofReal_one,mul_one]
  ring

theorem denominator_nonzero {zm:ℝ}(zp:0<zm)(w:ℂ)(hi:0≤w.im):
    denominator w zm≠0:=by
  intro H
  have E:=congrArg Complex.re H
  norm_num [denominator,Complex.mul_re,Complex.mul_im] at E
  nlinarith [mul_nonneg hi zp.le]

theorem true_boundary(w:ℂ){zm:ℝ}(h:denominator w zm≠0):
    retarded w zm zm=1:=by unfold retarded phase; simp [show 1-Complex.I*w*(zm:ℂ)=denominator w zm by rfl,h]

theorem actual_wave_equation(w:ℂ)(zm:ℝ){z:ℝ}(zp:0<z):
    radialDD w zm z-2/(z:ℂ)*radialD w zm z+w^2*retarded w zm z=0:=by
  unfold radialDD radialD retarded
  have Z:(z:ℂ)≠0:=by exact_mod_cast zp.ne'
  by_cases D:denominator w zm=0
  · simp [D]
  · field_simp [Z,D]
    try simp only [Complex.ofReal_one,mul_one]
    ring

/-- Actual lower-endpoint balancing force per unit displacement. -/
def applied(T L zm:ℝ)(w:ℂ):ℂ:=
  -(T*L^2/zm^2:ℝ)*deriv (retarded w zm) zm
def mass(T L zm:ℝ):ℝ:=T*L^2/zm

theorem exact_applied_force(T L:ℝ){zm:ℝ}(zp:0<zm)(w:ℂ):
    applied T L zm w= -(mass T L zm:ℂ)*w^2/denominator w zm:=by
  rw [applied,(actual_retarded_jet w zm zm).deriv]
  unfold radialD phase mass
  norm_num
  push_cast
  have Z:(zm:ℂ)≠0:=by exact_mod_cast zp.ne'
  by_cases D:denominator w zm=0
  · simp [D]
  · field_simp [Z,D] <;>ring

theorem no_upper_half_pole(T L:ℝ){zm:ℝ}(zp:0<zm)(w:ℂ)(hi:0≤w.im):
    denominator w zm≠0:=denominator_nonzero zp w hi

#print axioms actual_retarded_jet
#print axioms actual_retarded_jet2
#print axioms actual_wave_equation
#print axioms exact_applied_force
#print axioms no_upper_half_pole
end AdS5CFT4.Moduli.FiniteMassResponse
