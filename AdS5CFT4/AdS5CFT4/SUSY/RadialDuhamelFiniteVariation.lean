import AdS5CFT4.SUSY.RadialDuhamelCorrelationBound
import Mathlib.Analysis.Calculus.MeanValue
/-! A gap-free finite-coupling estimate of the actual regulated
radial reflection-channel correlator over a real segment. It
does not split states into individual primary branches and
therefore also controls degenerate/crossing physical packets.
The direct source derivative/renormalized contact and matrix
marginal derivative are retained as physical input. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialDuhamel
open Real Matrix Set FiniteSchur
open scoped Matrix.Norms.Operator
variable {I:Type*}[Fintype I][DecidableEq I]

theorem actual_gap_free_radial_variation(H C:ℝ→HMat I)(v w:ℝ→Option I→ℂ)
    (τ a b E₀ S M:ℝ)(hτ:0≤τ)(hab:a≤b)
    (HH:∀t∈Icc a b,(H t).IsHermitian)
    (G:∀t (ht:t∈Icc a b) i,E₀≤(HH t ht).eigenvalues i)
    (N:∀t∈Icc a b,normVecSq (v t)=1)
    (dH:∀t∈Icc a b,∀i j,HasDerivAt (fun s=>H s i j) (marginalMatrix (C t) i j) t)
    (dv:∀t∈Icc a b,∀i,HasDerivAt (fun s=>v s i) (w t i) t)
    (SS:∀t∈Icc a b,stateSize (w t)≤S)
    (MM:∀t∈Icc a b,measuredMatrixSize (C t)≤M):
    |(physicalRadialSource H v τ b).re-(physicalRadialSource H v τ a).re|≤
      Real.exp (-τ*E₀)*(2*S+2*π^2*τ*M)*(b-a):=by
  let F:=fun t=>(physicalRadialSource H v τ t).re
  let D:=fun t=>physicalRadialRealJet H (C t) v (w t) τ t
  have J(t:ℝ)(ht:t∈Icc a b):HasDerivWithinAt F (D t) (Icc a b) t:=
    (actual_radial_source_real_flow H (C t) v (w t) τ t (HH t ht) (dH t ht) (dv t ht)).hasDerivWithinAt
  have B(t:ℝ)(ht:t∈Ico a b):‖D t‖≤Real.exp (-τ*E₀)*(2*S+2*π^2*τ*M):=by
    have ht':t∈Icc a b:=Ico_subset_Icc_self ht
    rw [Real.norm_eq_abs]
    apply (actual_radial_real_jet_bound H (C t) v (w t) τ t E₀ hτ (HH t ht') (G t ht') (N t ht')).trans
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    exact add_le_add (mul_le_mul_of_nonneg_left (SS t ht') (by norm_num))
      (mul_le_mul_of_nonneg_left (MM t ht') (by positivity))
  have K:=norm_image_sub_le_of_norm_deriv_le_segment' J B b (right_mem_Icc.mpr hab)
  simpa only [F,Real.norm_eq_abs] using K

#print axioms actual_gap_free_radial_variation
end AdS5CFT4.SUSY.RadialDuhamel
