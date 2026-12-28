import AdS5CFT4.Protected.HopfCPCurvature
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Genuine Hopf curvature period on the CP¹ included in
CP². The nonzero period distinguishes the original nontrivial
circle bundle from its locally dual product circle with H flux.
CP¹ stereographic chart omits one point; the two polar charts'
connection transition and curvature agree. No worldsheet winding
Hilbert space or spin topology theorem is assumed here. -/
noncomputable section
namespace AdS5CFT4.Protected.HopfT
open Real MeasureTheory Filter Set
open scoped Topology

def capPrim(r:ℝ):ℝ:=r^2/(1+r^2)
def capDensity(r:ℝ):ℝ:=2*r/(1+r^2)^2
lemma capPrim_jet(r:ℝ):HasDerivAt capPrim (capDensity r) r:=by
  have H:(1+r^2:ℝ)≠0:=by positivity
  have D:=hasDerivAt_pow 2 r
  change HasDerivAt (fun t:ℝ=>t^2/(1+t^2)) (capDensity r) r
  convert D.fun_div (D.const_add 1) H using 1
  unfold capDensity;field_simp [H];ring
lemma capPrim_cont:Continuous capPrim:=by
  unfold capPrim
  exact (continuous_id.pow 2).div (continuous_const.add (continuous_id.pow 2)) (fun x=>by change (1+x^2:ℝ)≠0;positivity)
lemma capPrim_top:Tendsto capPrim atTop (𝓝 1):=by
  have H:Tendsto (fun r:ℝ=>1+r^2) atTop atTop:=tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop (by decide:(2:ℕ)≠0))
  have J:Tendsto (fun r:ℝ=>(1+r^2)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp H
  have E:capPrim=fun r=>1-(1+r^2)⁻¹:=by
    ext r;unfold capPrim;field_simp (disch:=positivity);ring
  rw [E];simpa using tendsto_const_nhds.sub J

theorem actual_radial_curvature_period:(∫r in Ioi (0:ℝ),capDensity r)=1:=by
  have H:=integral_Ioi_of_hasDerivAt_of_nonneg (a:=(0:ℝ)) capPrim_cont.continuousAt.continuousWithinAt
    (fun r _=>capPrim_jet r) (fun r hr=>by unfold capDensity;have H:0<r:=hr;positivity) capPrim_top
  simpa [capPrim] using H

def cp1Period:ℝ:=∫φ in (0:ℝ)..2*π,∫r in Ioi (0:ℝ),curvature (cp1 r φ) (cp1Rad φ) (cp1Ang r φ)
theorem actual_cp1_period:cp1Period=2*π:=by
  unfold cp1Period
  simp_rw [cp1_true_curvature]
  change (∫φ in (0:ℝ)..2*π,∫r in Ioi (0:ℝ),capDensity r)=2*π
  simp_rw [actual_radial_curvature_period]
  simp

theorem actual_cp1_radial_L1:IntegrableOn capDensity (Ioi (0:ℝ)):=Integrable.of_integral_ne_zero (by rw [actual_radial_curvature_period];norm_num)
/-- On overlap of CP¹ affine charts the second complex
coordinate is reciprocal: r′=1/r, φ′=−φ. Therefore its
connection coefficient against dφ differs by one unit. -/
theorem reciprocal_connection(r φ:ℝ)(hr:0<r):
    connection (cp1 r φ) (cp1Ang r φ)+connection (cp1 (r⁻¹) (-φ)) (cp1Ang (r⁻¹) (-φ))=1:=by
  rw [cp1_A_φ,cp1_A_φ]
  field_simp (disch:=positivity);ring

theorem hopf_first_period_number:cp1Period/(2*π)=1:=by
  rw [actual_cp1_period];field_simp [pi_ne_zero]
#print axioms actual_radial_curvature_period
#print axioms actual_cp1_period
#print axioms reciprocal_connection
#print axioms hopf_first_period_number
end AdS5CFT4.Protected.HopfT
