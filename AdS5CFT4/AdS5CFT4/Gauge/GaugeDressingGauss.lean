import AdS5CFT4.Gauge.GaugeDressingSurface
import Mathlib.MeasureTheory.Integral.Prod

/-! Explicit measured divergence/Fubini bridge for a periodic
transverse axis and the radial slab. In the purely radial
homogeneous sector the Gauss constraint also follows from genuine
stationarity against temporal variations with fixed endpoints; under
stated smoothness a polynomial-window test proves the converse.
Here the stationary first-variation density is the one already
computed from the actual Maxwell-plus-scalar action (temporal jet).
-/
noncomputable section
namespace AdS5CFT4.Gauge.Dressing
open MeasureTheory Set
open scoped Interval ContDiff

theorem actual_periodic_product_flux {X:Type*}[MeasurableSpace X]
    (μ:Measure X)[SFinite μ]{a b:ℝ}(hab:a≤b){f d:X→ℝ→ℝ}
    (D:∀x s,s∈[[a,b]]→HasDerivAt (f x) (d x s) s)
    (h:∀x,IntervalIntegrable (d x) MeasureTheory.volume a b)
    (P:∀x,f x b=f x a)
    (I:Integrable (fun v:X×ℝ=>d v.1 v.2)
      (μ.prod (MeasureTheory.volume.restrict (Ioc a b)))):
    (∫v:X×ℝ,d v.1 v.2 ∂(μ.prod (MeasureTheory.volume.restrict (Ioc a b))))=0:=by
  rw [integral_prod _ I]
  have Z(x:X):(∫s,d x s ∂(MeasureTheory.volume.restrict (Ioc a b)))=0:=by
    rw [←intervalIntegral.integral_of_le hab]
    exact periodic_transverse_flux (D x) (h x) (P x)
  simp_rw [Z]
  simp

theorem actual_weighted_side_zero {X:Type*}[MeasurableSpace X]
    (μ:Measure X)[SFinite μ]{b c:ℝ}(hb:b≤c){transverse:X→ℝ→ℝ}{Λ:ℝ→ℝ}
    (H:∀z,(∫x,transverse x z ∂μ)=0)
    (I:Integrable (fun v:X×ℝ=>Λ v.2*transverse v.1 v.2)
      (μ.prod (MeasureTheory.volume.restrict (Ioc b c)))):
    (∫x,(∫z in b..c,Λ z*transverse x z) ∂μ)=0:=by
  simp_rw [intervalIntegral.integral_of_le hb]
  rw [integral_integral_swap (f:=fun x z=>Λ z*transverse x z) I]
  simp [integral_const_mul,H]

/-- Actual local radial EL identity from the true first-variation
density −Π a′−ρ a, with a fixed-end perturbation of A_t.
No transverse terms in the homogeneous subsector. -/
theorem actual_homogeneous_EL {b c:ℝ}{PiE ρ a:ℝ→ℝ}
    (DP:∀z∈[[b,c]],DifferentiableAt ℝ PiE z)
    (DA:∀z∈[[b,c]],DifferentiableAt ℝ a z)
    (i1:IntervalIntegrable (fun z=>PiE z*deriv a z+ρ z*a z) MeasureTheory.volume b c)
    (i2:IntervalIntegrable (fun z=>(deriv PiE z-ρ z)*a z) MeasureTheory.volume b c)
    (U:a b=0)(V:a c=0):
    (∫z in b..c,-PiE z*deriv a z-ρ z*a z)=
      ∫z in b..c,(deriv PiE z-ρ z)*a z:=by
  have J(z:ℝ)(hz:z∈[[b,c]]):HasDerivAt (fun z=>PiE z*a z)
      ((PiE z*deriv a z+ρ z*a z)+(deriv PiE z-ρ z)*a z) z:=by
    apply (((DP z hz).hasDerivAt).mul ((DA z hz).hasDerivAt)).congr_deriv
    ring
  have H:=actual_divergence_axis J (i1.add i2)
  rw [intervalIntegral.integral_add i1 i2,U,V] at H
  simp at H
  have E:(fun z=>-PiE z*deriv a z-ρ z*a z)=(fun z=>-(PiE z*deriv a z+ρ z*a z)):=by
    funext z
    ring
  rw [E,intervalIntegral.integral_neg]
  linarith

/-! Converse with a smooth residual: a=(z-b)(c-z)(Π′−ρ) is a
genuine differentiable fixed-end variation. Testing it forces the
actual radial Gauss row at every interior point (not merely a formal
distribution substituted without proof). -/
theorem pointwise_Gauss_of_stationary {b c:ℝ}(hbc:b<c){PiE ρ:ℝ→ℝ}
    (D:ContDiff ℝ 2 PiE)(R:ContDiff ℝ 1 ρ)
    (stationary:∀a:ℝ→ℝ,ContDiff ℝ 1 a→a b=0→a c=0→
      (∫z in b..c,-PiE z*deriv a z-ρ z*a z)=0):
    ∀z∈Ioo b c,deriv PiE z=ρ z:=by
  let r:ℝ→ℝ:=fun z=>deriv PiE z-ρ z
  have D2:ContDiff ℝ (1+1) PiE:=by
    rw [show (1:ℕ∞ω)+1=2 by decide]
    exact D
  have dr:ContDiff ℝ 1 r:=D2.deriv'.sub R
  let a:ℝ→ℝ:=fun z=>(z-b)*(c-z)*r z
  have da:ContDiff ℝ 1 a:=by unfold a;fun_prop
  have A:a b=0:=by simp [a]
  have B:a c=0:=by simp [a]
  have I1:IntervalIntegrable (fun z=>PiE z*deriv a z+ρ z*a z) MeasureTheory.volume b c:=by
    apply Continuous.intervalIntegrable
    exact (D.continuous.mul (da.continuous_deriv (by norm_num))).add (R.continuous.mul da.continuous)
  have I2:IntervalIntegrable (fun z=>(deriv PiE z-ρ z)*a z) MeasureTheory.volume b c:=by
    apply Continuous.intervalIntegrable
    exact dr.continuous.mul da.continuous
  have J:=actual_homogeneous_EL
    (fun z _=>D.differentiable (by norm_num) z)
    (fun z _=>da.differentiable (by norm_num) z) I1 I2 A B
  rw [stationary a da A B] at J
  intro z hz
  by_contra hd
  have Z:0<∫s in b..c,(r s)*a s:=by
    apply intervalIntegral.integral_pos hbc (dr.continuous.mul da.continuous).continuousOn
    · intro s hs
      have E:r s*a s=(s-b)*(c-s)*(r s)^2:=by unfold a;ring
      change 0≤r s*a s
      rw [E]
      exact mul_nonneg (mul_nonneg (sub_nonneg.2 hs.1.le) (sub_nonneg.2 hs.2)) (sq_nonneg _)
    · refine ⟨z,⟨hz.1.le,hz.2.le⟩,?_⟩
      have E:r z*a z=(z-b)*(c-z)*(r z)^2:=by unfold a;ring
      change 0<r z*a z
      rw [E]
      exact mul_pos (mul_pos (sub_pos.2 hz.1) (sub_pos.2 hz.2))
        (sq_pos_of_ne_zero (sub_ne_zero.mpr hd))
  exact (ne_of_gt Z) J.symm

#print axioms actual_periodic_product_flux
#print axioms actual_weighted_side_zero
#print axioms actual_homogeneous_EL
#print axioms pointwise_Gauss_of_stationary
end AdS5CFT4.Gauge.Dressing
