import AdS5CFT4.Gauge.TwistedTriangleAttractor
import AdS5CFT4.Gauge.TwistedMagneticCentral
/-! Independent EH coefficient and Brown-Henneaux vs actual Cartan
anomaly extremization on the positive non-equal magnetic branch.
Flux quantization/global bundles and existence of the interpolating
flow remain external. -/
noncomputable section
namespace AdS5CFT4.Gauge.TwistedMagnetic.Triangle
open Real MeasureTheory
open AdS5CFT4.Moduli AdS5CFT4.Protected.Cartan
variable {Surf:Type*}[MeasurableSpace Surf]
theorem actual_bh (μ:Measure Surf)[IsFiniteMeasure μ]
    {a:ThreeR}(ha:Positive a){η L G5 G3:ℝ}(hη:0<η)(hl:0<L)(h5:0<G5)(h3:0<G3)
    (vol:μ.real Set.univ=2*π*η)(red:NewtonMatches μ (radius2Sq L a) G5 G3):
    MagneticBTZ.BH.central (radius3 L a) G3=
      (24*η)*(π*L^3/(8*G5))*(radius3 L a*radius2Sq L a/L^3):=by
  rw [(Newton_iff μ vol hη (radius2_pos ha hl) h5 h3).mp red]
  unfold MagneticBTZ.BH.central
  have hW:=radius2_pos ha hl
  field_simp [hl.ne',hη.ne',h5.ne',hW.ne',Real.pi_ne_zero] <;>ring

theorem actual_matched_central (μ:Measure Surf)[IsFiniteMeasure μ]
    {a:ThreeR}(ha:Positive a){η gs α L G10 G5 G3 r:ℝ}
    (hη:0<η)(hg:0<gs)(hα:0<α)(hl:0<L)(h10:0<G10)(h5:0<G5)(h3:0<G3)(hr:0<r)
    (N:ℕ)(hN:0<N)(vol:μ.real Set.univ=2*π*η)
    (flux:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)
    (red5:EHZeroModeMatches L G10 G5)(red3:NewtonMatches μ (radius2Sq L a) G5 G3):
    MagneticBTZ.BH.central (radius3 L a) G3=12*η*(N:ℝ)^2*prod a/D a ∧
    MagneticBTZ.BH.central (radius3 L a) G3=Anomaly.cTrial η (N^2) a (opt a 0) (opt a 1) ∧
    MagneticBTZ.BH.central (radius3 L a) G3-
      Anomaly.cTrial η (AdS5CFT4.Gauge.Anomaly.adjointDim N) a (opt a 0) (opt a 1)=
      12*η*prod a/D a:=by
  have V:((AdS5CFT4.Gauge.Anomaly.adjointDim N:ℕ):ℝ)+1=(N:ℝ)^2:=by
    exact_mod_cast AdS5CFT4.Gauge.Anomaly.actual_adjoint_rank N hN
  rw [actual_bh μ ha hη hl h5 h3 vol red3,D3_five_newton_factor hg hα hl h10 h5 hr N flux iib red5,
      actual_radius_product ha hl,actual_optimum ha,actual_optimum ha]
  push_cast
  refine ⟨by ring,by ring,?_⟩
  linear_combination (norm:=ring_nf) (12*η*prod a/D a)*V.symm
#print axioms actual_bh
#print axioms actual_matched_central
end AdS5CFT4.Gauge.TwistedMagnetic.Triangle
