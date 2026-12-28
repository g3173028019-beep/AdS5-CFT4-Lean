import AdS5CFT4.Perturbative.SmoothCircleFourierDecay
import AdS5CFT4.Perturbative.QSCNLOLaurentAlgebra
import Mathlib.Analysis.Fourier.AddCircle

/-! Actual Fourier reconstruction for C² periodic functions
on the physically normalized rapidity angle. Bind the measured
Lebesgue period of the QSC source to the genuine Haar Fourier
series on AddCircle(2π), including pointwise uniform readback. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.NLOLaurent
open Complex Real
open AdS5CFT4.Perturbative.QSC.Curvature (mode)
open scoped Topology
set_option backward.isDefEq.respectTransparency false

local instance period_pos : Fact (0<(2*π:ℝ)):=⟨by positivity⟩

def circleLift(f:ℝ→ℂ)(F:Continuous f)(P:Function.Periodic f (2*π)):C(AddCircle (2*π:ℝ),ℂ):=
  ⟨AddCircle.liftIoc (2*π) 0 f,AddCircle.liftIoc_zero_continuous (by simpa using (P 0).symm) F.continuousOn⟩

theorem circleLift_read(f:ℝ→ℂ)(F:Continuous f)(P:Function.Periodic f (2*π))(θ:ℝ):
    circleLift f F P (θ:AddCircle (2*π:ℝ))=f θ:=
  AddCircle.liftIoc_coe_apply_of_periodic P 0 θ

theorem physical_fourier_mode(k:ℤ)(θ:ℝ):
    AddCircle.fourier (T:=(2*π:ℝ)) k (θ:AddCircle (2*π:ℝ))=mode k θ:=by
  rw [AddCircle.fourier_coe_apply]
  unfold mode
  congr 1
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

theorem actual_fourierCoeff_circleLift(f:ℝ→ℂ)(F:Continuous f)(P:Function.Periodic f (2*π))(k:ℤ):
    AddCircle.fourierCoeff (circleLift f F P) k=fourierRead f k:=by
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0,fourier_interval]
  simp only [zero_add,smul_eq_mul,Complex.real_smul]
  push_cast
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [physical_fourier_mode,circleLift_read]
  ring

def smoothData(f:ℝ→ℂ)(D:ContDiff ℝ 2 f)(P:Function.Periodic f (2*π)):Data:=
  ⟨fourierRead f,smooth_fourier_abs f D P⟩

theorem smoothData_actual_read(f:ℝ→ℂ)(D:ContDiff ℝ 2 f)(P:Function.Periodic f (2*π))(θ:ℝ):
    (smoothData f D P).read θ=f θ:=by
  let L:=circleLift f D.continuous P
  have A:Summable (fun k=>‖AddCircle.fourierCoeff L k‖):=by
    simpa only [L,actual_fourierCoeff_circleLift] using smooth_fourier_abs f D P
  have H:=AddCircle.hasSum_fourier_series_apply_of_summable (f:=L) A.of_norm (θ:AddCircle (2*π:ℝ))
  rw [show L (θ:AddCircle (2*π:ℝ))=f θ from circleLift_read f D.continuous P θ] at H
  have E:(fun k:ℤ=>AddCircle.fourierCoeff L k • AddCircle.fourier k (θ:AddCircle (2*π:ℝ)))=
      (fun k:ℤ=>fourierRead f k*mode k θ):=by
    funext k
    rw [smul_eq_mul,physical_fourier_mode,show AddCircle.fourierCoeff L k=fourierRead f k from
      actual_fourierCoeff_circleLift f D.continuous P k]
  rw [E] at H
  exact H.tsum_eq

#print axioms smoothData_actual_read
end AdS5CFT4.Perturbative.QSC.NLOLaurent
