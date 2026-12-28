import AdS5CFT4.Perturbative.QSCCurvatureFourierBessel
import AdS5CFT4.Perturbative.QSCShortCutSourceSeries

/-! Actual bilateral Laurent modes on the physical unit circle.
Every ℓ¹ coefficient is recovered by a genuine measured Fourier
moment; hence reciprocal even/odd parity is forced at coefficient
level, not an independent assumption on the H/K projectors. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.NLOLaurent
open Complex Real MeasureTheory
open AdS5CFT4.Perturbative.QSC.Curvature (mode mode_norm mode_add mode_L1
  actual_mode_average avg circleMeasure circleMass)
set_option backward.isDefEq.respectTransparency false

def measured(c:ℤ→ℂ)(θ:ℝ):ℂ:=∑' k:ℤ,c k*mode k θ

theorem measured_abs(c:ℤ→ℂ)(C:Summable fun k=>‖c k‖)(θ:ℝ):
    Summable (fun k=>‖c k*mode k θ‖):=by simpa [norm_mul,mode_norm] using C

theorem measured_fourier(c:ℤ→ℂ)(C:Summable fun k=>‖c k‖)(j:ℤ):
    avg (fun θ=>measured c θ*mode (-j) θ)=c j:=by
  have I(k:ℤ):Integrable (fun θ=>c k*mode (k-j) θ) circleMeasure:=(mode_L1 _).const_mul _
  have U:Summable (fun k:ℤ=>∫θ,‖c k*mode (k-j) θ‖ ∂circleMeasure):=by
    simp only [norm_mul,mode_norm,mul_one,integral_const,Measure.real_def,circleMass,smul_eq_mul]
    exact C.mul_left _
  have E:(fun θ=>measured c θ*mode (-j) θ)=fun θ=>∑'k:ℤ,c k*mode (k-j) θ:=by
    funext θ
    unfold measured
    rw [←tsum_mul_right]
    apply tsum_congr
    intro k
    rw [sub_eq_add_neg,mode_add,mul_assoc]
  unfold avg
  rw [E,←integral_tsum_of_summable_integral_norm I U,←tsum_mul_left]
  have T(k:ℤ):1/(2*(π:ℂ))*(∫θ,c k*mode (k-j) θ ∂circleMeasure)=
      if k=j then c j else 0:=by
    rw [integral_const_mul]
    have J:=actual_mode_average (k-j)
    unfold avg at J
    rw [mul_left_comm,J]
    by_cases H:k=j
    · simp [H]
    · simp [H,sub_ne_zero.mpr H]
  simp_rw [T]
  rw [tsum_eq_single j]
  · simp
  · intro k K;simp [K]

theorem mode_neg_arg(k:ℤ)(θ:ℝ):mode k (-θ)=mode (-k) θ:=by
  unfold mode
  push_cast
  congr 1
  ring

def reflect(c:ℤ→ℂ)(k:ℤ):ℂ:=c (-k)

theorem reflect_abs(c:ℤ→ℂ)(C:Summable fun k=>‖c k‖):
    Summable (fun k=>‖reflect c k‖):=C.comp_injective neg_injective

theorem measured_reflect(c:ℤ→ℂ)(θ:ℝ):measured (reflect c) θ=measured c (-θ):=by
  unfold measured reflect
  rw [←(Equiv.neg ℤ).tsum_eq (fun k=>c k*mode k (-θ))]
  apply tsum_congr
  intro k
  simp [mode_neg_arg]

theorem actual_reciprocal_coeff(c:ℤ→ℂ)(C:Summable fun k=>‖c k‖)(s:ℂ)
    (H:∀θ:ℝ,measured c (-θ)=s*measured c θ)(j:ℤ):c (-j)=s*c j:=by
  have A:=measured_fourier (reflect c) (reflect_abs c C) j
  change avg (fun θ=>measured (reflect c) θ*mode (-j) θ)=c (-j) at A
  simp_rw [measured_reflect,H] at A
  have E:(fun θ=>s*measured c θ*mode (-j) θ)=fun θ=>s*(measured c θ*mode (-j) θ):=by
    funext θ;ring
  rw [E] at A
  unfold avg at A
  rw [integral_const_mul,mul_left_comm] at A
  change s*avg (fun θ=>measured c θ*mode (-j) θ)=c (-j) at A
  rw [measured_fourier c C j] at A
  exact A.symm

#print axioms measured_fourier
#print axioms actual_reciprocal_coeff
end AdS5CFT4.Perturbative.QSC.NLOLaurent
