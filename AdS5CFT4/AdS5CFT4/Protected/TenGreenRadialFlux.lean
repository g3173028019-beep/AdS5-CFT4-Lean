import AdS5CFT4.Protected.TenGreenRadialODE
import AdS5CFT4.Protected.S5SpectralWeylVolume
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The actual radial flux of each coefficient has unit source at
the AdS5 coincidence limit. The area coefficient comes from the
measured Euclidean five-ball, and the hyperbolic radial density from
the sinh radial metric; the source is not fitted to the 10d sum.
This is the scalar radial flux and regular normalizable falloff,
not a theorem about retarded Lorentzian prescriptions. -/
noncomputable section
namespace AdS5CFT4.Protected.TenGreen.Radial
open Filter Set Real MeasureTheory
open scoped Topology
def canonical(k:ℕ)(r:ℝ):ℝ:=raw k r/(2*π^2)
def shellArea:ℝ:=((volume:Measure S5Spectral.Mom5).toSphere).real univ
theorem measured_area:shellArea=8*π^2/3:=by
  unfold shellArea
  rw [Measure.toSphere_real_apply_univ]
  change (Module.finrank ℝ S5Spectral.Mom5:ℝ)*S5Spectral.actualMomentumBall=_
  rw [S5Spectral.momentum_ball_volume]
  norm_num [S5Spectral.Mom5] <;>ring
def volR(r:ℝ):ℝ:=((1-r^2)/(2*r))^4
lemma hyperbolic_density (s:ℝ):volR (Real.exp (-s))=Real.sinh s^4:=by
  unfold volR
  rw [Real.sinh_eq]
  have E:Real.exp (-s)≠0:=(Real.exp_pos _).ne'
  rw [Real.exp_neg]
  field_simp [(Real.exp_pos s).ne']
  all_goals ring
lemma raw_differentiable (k:ℕ){r:ℝ}(h:r∈Ioo (0:ℝ) 1):
    DifferentiableAt ℝ (raw k) r:=by
  unfold raw
  exact ((dif_basis (k+3) 2 h).const_mul _).sub ((dif_basis (k+5) 2 h).const_mul _)
lemma derivative_canonical (k:ℕ){r:ℝ}(h:r∈Ioo (0:ℝ) 1):
    D (canonical k) r=first k r/(2*π^2):=by
  unfold canonical
  have E:(fun r:ℝ=>raw k r/(2*π^2))=fun r:ℝ=>(2*π^2)⁻¹*raw k r:=by funext x;ring
  rw [E,D_scale _ (raw_differentiable k h),actual_first k h]
  ring
def flux (k:ℕ)(r:ℝ):ℝ:=shellArea*volR r*D (canonical k) r
def fluxPolynomial (k:ℕ)(r:ℝ):ℝ:=
   (((k:ℝ)+3)*((k:ℝ)+4)*r^k*(1-r^2)+6*((k:ℝ)+3)*r^(k+2)-
   ((k:ℝ)+1)*((k:ℝ)+6)*r^(k+2)*(1-r^2)-6*((k:ℝ)+1)*r^(k+4))/12
theorem radial_flux_exact (k:ℕ){r:ℝ}(h:r∈Ioo (0:ℝ) 1):flux k r=fluxPolynomial k r:=by
  unfold flux fluxPolynomial
  rw [measured_area,derivative_canonical k h]
  unfold volR first basis
  simp only [Nat.add_assoc,pow_add]
  have D:1-r^2≠0:=(den_pos h).ne'
  have R:r≠0:=(mem_Ioo.mp h).1.ne'
  field_simp [D,R,Real.pi_ne_zero]
  ring
theorem unit_radial_source (k:ℕ):Tendsto (flux k) (𝓝[<] (1:ℝ)) (𝓝 1):=by
  have C:Continuous (fluxPolynomial k):=by unfold fluxPolynomial;fun_prop
  have V:fluxPolynomial k 1=1:=by simp [fluxPolynomial];ring
  have H:=C.continuousAt (x:=(1:ℝ))
  change Tendsto (fluxPolynomial k) (𝓝 1) (𝓝 (fluxPolynomial k 1)) at H
  rw [V] at H
  apply (H.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))] with r h1 h0
  exact (radial_flux_exact k ⟨h0,h1⟩).symm
lemma ordinary_radial_read (k:ℕ)(r:ℝ):
    canonical k r=r^(k+4)*(((k:ℝ)+3)-((k:ℝ)+1)*r^2)/(2*π^2*(1-r^2)^3):=by
  unfold canonical raw basis
  rw [show k+5+1=k+3+1+2 by omega,pow_add]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
theorem normalizable_falloff (k:ℕ):
    Tendsto (fun r:ℝ=>canonical k r/r^(k+4)) (𝓝[>] 0) (𝓝 (((k:ℝ)+3)/(2*π^2))):=by
  let f:=fun r:ℝ=>(((k:ℝ)+3)-((k:ℝ)+1)*r^2)/(2*π^2*(1-r^2)^3)
  have C:ContinuousAt f 0:=by unfold f;fun_prop (disch:=norm_num [Real.pi_ne_zero])
  have V:f 0=((k:ℝ)+3)/(2*π^2):=by unfold f;norm_num
  have E:Tendsto f (𝓝[>] 0) (𝓝 (f 0)):=C.tendsto.mono_left nhdsWithin_le_nhds
  rw [V] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with r h
  have R:r≠0:=(show 0<r from h).ne'
  rw [ordinary_radial_read]
  unfold f
  field_simp [R]
#print axioms unit_radial_source
#print axioms normalizable_falloff
end AdS5CFT4.Protected.TenGreen.Radial
