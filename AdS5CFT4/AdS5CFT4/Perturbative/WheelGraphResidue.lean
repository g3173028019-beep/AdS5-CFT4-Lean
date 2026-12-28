import AdS5CFT4.Perturbative.WheelCartesianPeriod
import AdS5CFT4.Perturbative.WheelRoundChart
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Absolute primitive graph period and its common-scale residue

The four-spoke primitive wheel is the master I₅ in table C.8 of
Fiamberti et al., arXiv:0806.2095. The Euclidean integral below uses
d⁴x/π² at each projectively free vertex.  For the dimensionless logarithmic
scale, 4 loops at d=4−2ε supply the homogeneous damping exponent 8ε.
Only this scale is regulated here, not the dimension of the angular space.
Other masters enter the full four-loop gauge-theory answer. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Wheel
open Real Filter Set MeasureTheory
open scoped Chart
set_option linter.unusedSimpArgs false

def graph (p:Radii×Angles):=projective p.1 p.2
theorem prop_nonneg {r s x:ℝ} (R:0≤r) (S:0≤s) (X:x≤1) : 0≤propagator r s x:=by
  unfold propagator;apply div_nonneg zero_le_one
  nlinarith [sq_nonneg (r-s),mul_nonneg (mul_nonneg R S) (sub_nonneg.mpr X)]
theorem graph_nonneg (p:Radii×Angles) : 0≤graph p:=by
  obtain ⟨A,B,C,D⟩:=chart_ranges p.2
  have W:0≤weight p.2:=by unfold weight;positivity
  unfold graph projective
  exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg (prop_nonneg zero_le_one (exp_pos _).le A.2)
      (prop_nonneg (exp_pos _).le (exp_pos _).le B.2)) (prop_nonneg zero_le_one (exp_pos _).le C.2))
      (prop_nonneg (exp_pos _).le (exp_pos _).le D.2))
theorem four_dimensional_wheel : Integrable graph ∧ (∫p:Radii×Angles,graph p)=20*Konishi.zeta 5:=by
  have M:Measurable graph:=by unfold graph projective weight propagator cosA cosB cosC cosD dot;fun_prop
  have A:∀ᵐ P:Radii, Integrable (projective P):=by
    filter_upwards [separated_ae] with P S
    have H:=spectral_shell S
    have Z:0<radTerm 0 P:=by unfold radTerm rimRad fourEdges green;positivity
    have K:=H.summable.le_tsum 0 (by intro i _;unfold radTerm rimRad fourEdges green;positivity)
    apply Integrable.of_integral_ne_zero;rw [actual_slice,←H.tsum_eq];exact (Z.trans_le K).ne'
  have F:Integrable graph:=by
    change Integrable graph (volume.prod volume)
    apply (integrable_prod_iff M.aestronglyMeasurable).mpr
    refine ⟨A,?_⟩
    have N (p:Radii) (v:Angles) : ‖projective p v‖=projective p v := Real.norm_of_nonneg (graph_nonneg (p,v))
    change Integrable (fun p:Radii=>∫v:Angles,‖projective p v‖)
    simp_rw [N];exact four_spoke_period.1
  refine ⟨F,?_⟩
  rw [show (volume:Measure (Radii×Angles))=volume.prod volume from rfl,integral_prod _ F]
  exact four_spoke_period.2

def scaleFactor (ε:ℝ) :=∫r in Ioi (1:ℝ),2*r^(-1-8*ε)
theorem actual_scale {ε:ℝ} (H:0<ε) : scaleFactor ε=1/(4*ε):=by
  unfold scaleFactor;rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,one_rpow]
  field_simp [H.ne',show -1-8*ε+1≠0 by linarith];ring
theorem analytically_regulated {ε:ℝ} (H:0<ε):
    ((4*π)^8)⁻¹*(∫p:Radii×Angles,graph p)*scaleFactor ε=
      ((4*π)^8)⁻¹*(5*Konishi.zeta 5)/ε:=by
  rw [four_dimensional_wheel.2,actual_scale H];ring

/-- Equality with the simple pole in a dimensionally continued calculation
requires only continuity of THAT normalized dimension-dependent projective
period at ε=0; this statement does not assume its Laurent coefficient. -/
theorem dimensional_residue {F:ℝ→ℝ} (H:Tendsto F (nhdsWithin 0 (Ioi 0)) (nhds (∫p:Radii×Angles,graph p))) :
    Tendsto (fun ε=>ε*(F ε*scaleFactor ε)) (nhdsWithin 0 (Ioi 0)) (nhds (5*Konishi.zeta 5)):=by
  rw [four_dimensional_wheel.2] at H
  apply (show Tendsto (fun ε=>F ε/4) _ (nhds (5*Konishi.zeta 5)) by convert H.div_const 4 using 1 <;>ring).congr'
  filter_upwards [self_mem_nhdsWithin (a:= (0:ℝ)) (s:=Ioi 0)] with ε E
  rw [actual_scale E];field_simp [(show 0<ε from E).ne']

end AdS5CFT4.Perturbative.Wheel
#print axioms AdS5CFT4.Perturbative.Wheel.four_dimensional_wheel
#print axioms AdS5CFT4.Perturbative.Wheel.dimensional_residue
