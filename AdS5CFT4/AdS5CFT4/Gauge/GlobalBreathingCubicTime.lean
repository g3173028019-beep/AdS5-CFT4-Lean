import AdS5CFT4.Gauge.GlobalBreathingCubicResonance
/-! Actual periodic time projection of the selected global AdS5
breathing cubic interaction. All signed frequency resonances
with spherical modes vanish, not only a particular lowest
triple. For any finite mode superposition this removes the
second-order resonant forcing projected onto each positive
normal-mode frequency (fixed background cubic channel only). -/
noncomputable section
namespace AdS5CFT4.Gauge.GlobalBreathing
open Complex Real Polynomial Filter Set MeasureTheory Finset
open AdS5CFT4.Moduli.GlobalKG
open scoped Topology Interval BigOperators

def W(n:ℕ):ℤ:=8+2*(n:ℤ)
def signed(n:ℕ)(sgn:Bool):ℤ:=if sgn then W n else -W n
def residual(i j k:ℕ)(si sj:Bool):ℤ:=W k-signed i si-signed j sj
def fourier(d:ℤ)(t:ℝ):ℂ:=Complex.exp (I*(d:ℂ)*(t:ℂ))
def timeProjection(d:ℤ):ℂ:=∫t in (0:ℝ)..2*Real.pi,fourier d t

theorem actual_fourier_jet(d:ℤ)(t:ℝ):
    HasDerivAt (fourier d) (I*(d:ℂ)*fourier d t) t:=by
  unfold fourier
  apply (((hasDerivAt_id' t).ofReal_comp.const_mul (I*(d:ℂ))).cexp).congr_deriv
  simp
  ring
theorem periodic_fourier(d:ℤ):fourier d (2*Real.pi)=1:=by
  unfold fourier
  push_cast
  rw [show I*(d:ℂ)*(2*(Real.pi:ℂ))=(d:ℂ)*(2*Real.pi*I) by ring,
    Complex.exp_intCast_mul,Complex.exp_two_pi_mul_I,one_zpow]
theorem temporal_filter(d:ℤ):timeProjection d=if d=0 then (2*Real.pi:ℝ) else 0:=by
  by_cases dz:d=0
  · subst d
    simp [timeProjection,fourier,Complex.real_smul]
  · rw [if_neg dz]
    have H:I*(d:ℂ)≠0:=mul_ne_zero I_ne_zero (by exact_mod_cast dz)
    have D(t:ℝ):HasDerivAt (fun t=>fourier d t/(I*(d:ℂ))) (fourier d t) t:=by
      apply ((actual_fourier_jet d t).div_const (I*(d:ℂ))).congr_deriv
      field_simp [H]
    have C:Continuous (fourier d):=continuous_iff_continuousAt.mpr fun t=>(actual_fourier_jet d t).continuousAt
    unfold timeProjection
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>D t) (C.intervalIntegrable _ _),
      periodic_fourier]
    simp [fourier]

theorem cubic_symm(L:ℝ)(i j k:ℕ):
    cubicCoupling L i j k=cubicCoupling L i k j ∧
    cubicCoupling L i j k=cubicCoupling L j k i:=by
  unfold cubicCoupling
  constructor <;>apply intervalIntegral.integral_congr <;>intro x hx <;>ring

theorem signed_resonant_zero {L:ℝ}(hl:0<L)(i j k:ℕ)(si sj:Bool)
    (h:residual i j k si sj=0):cubicCoupling L i j k=0:=by
  cases si <;>cases sj <;>simp [residual,signed,W] at h
  · exfalso;omega
  · have E:j=i+k+4:=by omega
    rw [(cubic_symm L i j k).1]
    exact (actual_resonant_coupling hl i k j ((sum_resonance i k j).mpr E)).2
  · have E:i=j+k+4:=by omega
    rw [(cubic_symm L i j k).2]
    exact (actual_resonant_coupling hl j k i ((sum_resonance j k i).mpr E)).2
  · have E:k=i+j+4:=by omega
    exact (actual_resonant_coupling hl i j k ((sum_resonance i j k).mpr E)).2

def projected(L:ℝ)(i j k:ℕ)(si sj:Bool):ℂ:=
  (cubicCoupling L i j k:ℝ)*timeProjection (residual i j k si sj)
theorem actual_projected_zero {L:ℝ}(hl:0<L)(i j k:ℕ)(si sj:Bool):projected L i j k si sj=0:=by
  unfold projected
  rw [temporal_filter]
  split_ifs with H
  · rw [signed_resonant_zero hl i j k si sj H,Complex.ofReal_zero,zero_mul]
  · simp

/-- Arbitrary finite complex coefficients in the real scalar
positive/negative frequency decomposition: each signed projected
cubic term vanishes individually. -/
theorem no_finite_cubic_secular {L:ℝ}(hl:0<L)(M:Finset ℕ)(k:ℕ)
    (c:ℕ→Bool→ℂ):
    (∑i∈M,∑j∈M,∑si:Bool,∑sj:Bool,c i si*c j sj*projected L i j k si sj)=0:=by
  simp_rw [actual_projected_zero hl,mul_zero,Finset.sum_const_zero]

#print axioms temporal_filter
#print axioms signed_resonant_zero
#print axioms actual_projected_zero
#print axioms no_finite_cubic_secular
end AdS5CFT4.Gauge.GlobalBreathing
