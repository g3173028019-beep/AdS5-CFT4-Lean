import AdS5CFT4.Gauge.GlobalBreathingCubicPotential
import AdS5CFT4.Gauge.GlobalBreathingJacobiTriangular
/-! Selected actual fixed-global-AdS5 breathing mode cubic
resonance selection. The SO(4)-singlet global scalar has Δ=8,
ω_n=8+2n. The original invariant bulk volume (different from
the KG norm measure) yields a cubic radial overlap. The
polynomial left after eliminating the exact physical
prefactors has strictly smaller degree than the resonant
highest mode, so the full three-wave sum-frequency coupling
vanishes even though the original local cubic interaction is
nonzero. Not a statement about quartic resonances or nonlinear
stability including gravity backreaction. -/
noncomputable section
namespace AdS5CFT4.Gauge.GlobalBreathing
open Real Polynomial MeasureTheory
open AdS5CFT4.Moduli.GlobalKG
open AdS5CFT4.Moduli.VolumeWarp
open scoped Polynomial Interval

def cubicTest(i j:ℕ):ℝ[X]:=poly 8 0 i*poly 8 0 j*(1-X)^3

theorem cubic_degree(i j:ℕ):(cubicTest i j).natDegree ≤ i+j+3:=by
  have h1:(poly 8 0 i).natDegree=i:=degree_actual (by norm_num) 0 i
  have h2:(poly 8 0 j).natDegree=j:=degree_actual (by norm_num) 0 j
  have H:(1-X:ℝ[X]).natDegree≤1:=
    (natDegree_sub_le (1:ℝ[X]) X).trans (by simp)
  exact natDegree_mul_le_of_le (natDegree_mul_le_of_le h1.le h2.le)
    (by simpa using natDegree_pow_le_of_le 3 H)

theorem sum_resonance(i j k:ℕ):
    omega 8 0 k=omega 8 0 i+omega 8 0 j ↔ k=i+j+4:=by
  unfold omega
  push_cast
  norm_num
  constructor
  · intro H
    have E:(k:ℝ)=i+j+4:=by linarith
    exact_mod_cast E
  · rintro rfl
    push_cast
    ring

theorem mode8(n:ℕ)(x:ℝ):mode 8 0 n x=(1-x)^4*(poly 8 0 n).eval x:=by
  unfold mode AdS4CFT3.GlobalSpectrum.prefactor
  norm_num [Real.rpow_natCast]

def cubicOverlap(L:ℝ)(i j k:ℕ):ℝ:=
  ∫x in (0:ℝ)..1,AdS5CFT4.Moduli.GlobalKG.volume L x*mode 8 0 i x*mode 8 0 j x*mode 8 0 k x

theorem physical_integrand {L x:ℝ}(hl:0<L)(hx:0<x)(hy:x<1)(i j k:ℕ):
    AdS5CFT4.Moduli.GlobalKG.volume L x*mode 8 0 i x*mode 8 0 j x*mode 8 0 k x=
      L^5/2*(radialWeight 8 0 x*(poly 8 0 k).eval x*(cubicTest i j).eval x):=by
  simp_rw [mode8]
  unfold AdS5CFT4.Moduli.GlobalKG.volume radialWeight cubicTest
  norm_num [Real.rpow_natCast]
  field_simp [(sub_pos.mpr hy).ne'] <;>ring

theorem actual_overlap(L:ℝ)(hl:0<L)(i j k:ℕ):
    cubicOverlap L i j k=L^5/2*inner 8 0 k (cubicTest i j):=by
  unfold cubicOverlap inner
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro x hx
  exact physical_integrand hl hx.1 hx.2 i j k

theorem resonant_overlap_zero {L:ℝ}(hl:0<L)(i j k:ℕ)
    (res:omega 8 0 k=omega 8 0 i+omega 8 0 j):
    cubicOverlap L i j k=0:=by
  have E: k=i+j+4:=(sum_resonance i j k).mp res
  rw [actual_overlap L hl]
  have D:(cubicTest i j).natDegree<k:=by
    have H:=cubic_degree i j
    omega
  rw [annihilate_polynomial (by norm_num:2≤(8:ℝ)) 0 k _ D,mul_zero]

/-- Third ordinary local variation of the original potential action
along the selected mode, with two independent external amplitudes.
This connects the cubic radial coefficient to the real local
potential, rather than defining an arbitrary zero vertex. -/
theorem actual_third_variation(L x:ℝ)(i j k:ℕ):
    HasDerivAt (fun ε:ℝ=> -(AdS5CFT4.Moduli.GlobalKG.volume L x)*deriv (deriv (phiPotential L)) (ε*mode 8 0 k x)*
      mode 8 0 i x*mode 8 0 j x)
      (-(AdS5CFT4.Moduli.GlobalKG.volume L x)*Vd L 3 0*mode 8 0 k x*mode 8 0 i x*mode 8 0 j x) 0:=by
  have D:HasDerivAt (fun ε:ℝ=>ε*mode 8 0 k x) (mode 8 0 k x) 0:=by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (mode 8 0 k x))
  have J:=((actual_third L).comp_of_eq 0 D (by simp)).const_mul (-(AdS5CFT4.Moduli.GlobalKG.volume L x))
  apply ((J.mul_const (mode 8 0 i x)).mul_const (mode 8 0 j x)).congr_deriv
  ring

def cubicCoupling(L:ℝ)(i j k:ℕ):ℝ:=
    ∫x in (0:ℝ)..1, -(AdS5CFT4.Moduli.GlobalKG.volume L x)*Vd L 3 0*mode 8 0 k x*mode 8 0 i x*mode 8 0 j x

theorem actual_resonant_coupling {L:ℝ}(hl:0<L)(i j k:ℕ)
    (res:omega 8 0 k=omega 8 0 i+omega 8 0 j):
    Vd L 3 0≠0 ∧ cubicCoupling L i j k=0:=by
  constructor
  · rw [cubic_coefficient hl];exact (potential_cubic_nonzero hl).2
  · have E:(fun x=> -(AdS5CFT4.Moduli.GlobalKG.volume L x)*Vd L 3 0*mode 8 0 k x*mode 8 0 i x*mode 8 0 j x)=
      fun x=> -(Vd L 3 0)*(AdS5CFT4.Moduli.GlobalKG.volume L x*mode 8 0 i x*mode 8 0 j x*mode 8 0 k x):=by
      funext x;ring
    unfold cubicCoupling
    rw [E,intervalIntegral.integral_const_mul]
    change -(Vd L 3 0)*cubicOverlap L i j k=0
    rw [resonant_overlap_zero hl i j k res,mul_zero]
#print axioms sum_resonance
#print axioms physical_integrand
#print axioms resonant_overlap_zero
#print axioms actual_third_variation
#print axioms actual_resonant_coupling
end AdS5CFT4.Gauge.GlobalBreathing
