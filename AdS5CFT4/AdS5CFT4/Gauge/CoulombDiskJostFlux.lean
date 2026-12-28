import AdS5CFT4.Gauge.CoulombDiskJostIR
import Mathlib.Analysis.Calculus.MeanValue
/-! Actual conserved Schrödinger Wronskian for the genuine
above-gap incoming branch, independent of UV boundary
renormalization. With real coefficients it equals the IR
plane-wave flux 2kp everywhere in the open exterior. -/
noncomputable section
namespace AdS5CFT4.Gauge.CoulombDiskJost
open Complex Set Filter
open AdS5CFT4.Moduli.RGWall.Disk.CB (k kpos)
open AdS5CFT4.Gauge.CoulombDiskCurrent (commonV)
open scoped Topology ComplexConjugate
theorem actual_conserved_flux {L a z ω:ℝ}(hl:0<L)(ha:0<a)(hz:0<z)(p:ℝ)
    (M:ω^2=k L a^2*(1+4*p^2)):
    HasDerivAt (schrFlux (k L a) p) 0 z:=by
  have A:=actual_jost_jets (kpos hl ha) hz p
  have E:=actual_jost_original_sch hl ha hz p M
  have C:=conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z A.1
  unfold schrFlux
  apply (imCLM.hasFDerivAt.comp_hasDerivAt z (C.fun_mul A.2)).congr_deriv
  have B:jostDD (k L a) p z= -((ω^2-commonV L a z:ℝ):ℂ)*jost (k L a) p z:=by
    linear_combination E
  change _=0
  -- Keep the two field values opaque: no expansion of the Gauss series.
  change (conj (jostD (k L a) p z)*jostD (k L a) p z+
    conj (jost (k L a) p z)*jostDD (k L a) p z).im=0
  rw [B]
  generalize jost (k L a) p z=u
  generalize jostD (k L a) p z=v
  generalize ω^2-commonV L a z=w
  simp only [Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im]
  ring
theorem actual_flux_constant {L a ω:ℝ}(hl:0<L)(ha:0<a)(p:ℝ)
    (M:ω^2=k L a^2*(1+4*p^2)):
    ∀z>0,schrFlux (k L a) p z=2*k L a*p:=by
  have E:DifferentiableOn ℝ (schrFlux (k L a) p) (Ioi 0):=
    fun z hz=>(actual_conserved_flux hl ha hz p M).differentiableAt.differentiableWithinAt
  obtain ⟨v,C⟩:=isOpen_Ioi.exists_is_const_of_deriv_eq_zero
    (convex_Ioi (0:ℝ)).isPreconnected E
      (fun z hz=>(actual_conserved_flux hl ha hz p M).deriv)
  have V:Tendsto (schrFlux (k L a) p) atTop (𝓝 v):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    exact (C z hz).symm
  have H:=tendsto_nhds_unique V (actual_IR_flux (kpos hl ha) p)
  intro z hz
  exact (C z hz).trans H
#print axioms actual_conserved_flux
#print axioms actual_flux_constant
end AdS5CFT4.Gauge.CoulombDiskJost
