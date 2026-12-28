import AdS5CFT4.Gauge.TwistedMagneticBPS
import AdS5CFT4.Gauge.TwistedMagneticAnomaly
import AdS5CFT4.Gauge.MagneticBrownHenneaux
import AdS5CFT4.Moduli.D3Newton
/-! Independent 3d gravitonic central charge from the physical metric
and genuine EH reduction over the compact hyperbolic surface. Its
unit-curvature volume 2πη=4π(g−1) is the Gauss–Bonnet input, with
finite actual angular measure. The already checked original Bañados
chiral metric variation fixes Brown–Henneaux c=3ℓ/(2G3). The D3
normalization is independently computed from the 5-form and S5
Newton reduction. No identification of c with a field-side anomaly
as an input. -/
noncomputable section
namespace AdS5CFT4.Gauge.TwistedMagnetic
open Matrix Real MeasureTheory
open AdS5CFT4.Moduli
open scoped BigOperators
abbrev Block := Matrix (Fin 3) (Fin 3) ℝ

theorem surface_volume {W y:ℝ}(hw:0<W)(hy:0<y):
    sqrt |(Matrix.of (hg W y)).det|=W/y^2:=by
  have p:0<W/y^2:=by positivity
  rw [Matrix.det_fin_two]
  simpa [hg,abs_of_nonneg (mul_nonneg p.le p.le),←sq,Real.sqrt_sq p.le]

theorem true_eh_volume (g:Block) {W y:ℝ}(hw:0<W)(hy:0<y):
    sqrt |(Matrix.fromBlocks g (0:Matrix (Fin 3) P ℝ) 0 (Matrix.of (hg W y))).det| =
    sqrt |g.det| *(W/y^2):=by
  rw [Matrix.det_fromBlocks_zero₂₁,abs_mul,Real.sqrt_mul (abs_nonneg _),surface_volume hw hy]

section Measure
variable {Surf:Type*}[MeasurableSpace Surf]
def reduced3EH (μ:Measure Surf)(W G5 R:ℝ):ℝ:=
    ∫_ :Surf,W*R/(16*π*G5) ∂μ
def NewtonMatches (μ:Measure Surf)(W G5 G3:ℝ):Prop:=
    ∀R:ℝ,reduced3EH μ W G5 R=R/(16*π*G3)

theorem actual_reduction (μ:Measure Surf)[IsFiniteMeasure μ] {η:ℝ}
    (vol:μ.real Set.univ=2*π*η)(W G5 R:ℝ):
    reduced3EH μ W G5 R=(2*π*η)*W*R/(16*π*G5):=by
  simp [reduced3EH,vol,smul_eq_mul];ring

theorem Newton_iff (μ:Measure Surf)[IsFiniteMeasure μ] {η W G5 G3:ℝ}
    (vol:μ.real Set.univ=2*π*η)(hη:0<η)(hw:0<W)(h5:0<G5)(h3:0<G3):
    NewtonMatches μ W G5 G3 ↔ G3=G5/(2*π*η*W):=by
  unfold NewtonMatches
  simp_rw [actual_reduction μ vol]
  constructor
  · intro H
    have E:=H 1
    apply (eq_div_iff (by positivity)).mpr
    field_simp [Real.pi_ne_zero,h3.ne',h5.ne'] at E
    linear_combination E
  · rintro rfl R
    field_simp [Real.pi_ne_zero,hη.ne',hw.ne',h5.ne'] <;>ring

theorem actual_central (μ:Measure Surf)[IsFiniteMeasure μ] {η L G5 G3:ℝ}
    (vol:μ.real Set.univ=2*π*η)(hη:0<η)(hL:0<L)(h5:0<G5)(h3:0<G3)
    (red:NewtonMatches μ (areaScale L) G5 G3):
    MagneticBTZ.BH.central (ell L) G3=(16*η/3)*(π*L^3/(8*G5)):=by
  have p:0<areaScale L:=by unfold areaScale;positivity
  rw [(Newton_iff μ vol hη p h5 h3).mp red]
  unfold MagneticBTZ.BH.central ell areaScale
  field_simp [hη.ne',hL.ne',h5.ne',Real.pi_ne_zero] <;>ring

theorem true_D3_central (μ:Measure Surf)[IsFiniteMeasure μ]
    {gs α L G10 G5 G3 r η:ℝ}(hg:0<gs)(ha:0<α)(hL:0<L)(h10:0<G10)
    (h5:0<G5)(h3:0<G3)(hr:0<r)(hη:0<η)(N:ℕ)
    (vol:μ.real Set.univ=2*π*η)
    (flux:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)
    (red5:EHZeroModeMatches L G10 G5)
    (red3:NewtonMatches μ (areaScale L) G5 G3):
    MagneticBTZ.BH.central (ell L) G3=4*η*(N:ℝ)^2/3:=by
  rw [actual_central μ vol hη hL h5 h3 red3,
    D3_five_newton_factor hg ha hL h10 h5 hr N flux iib red5]
  ring

theorem true_dictionary (μ:Measure Surf)[IsFiniteMeasure μ]
    {gs α L G10 G5 G3 r η:ℝ}(hg:0<gs)(ha:0<α)(hL:0<L)(h10:0<G10)
    (h5:0<G5)(h3:0<G3)(hr:0<r)(hη:0<η)(N:ℕ)(hN:0<N)
    (vol:μ.real Set.univ=2*π*η)
    (flux:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)
    (red5:EHZeroModeMatches L G10 G5)
    (red3:NewtonMatches μ (areaScale L) G5 G3):
    MagneticBTZ.BH.central (ell L) G3=
      Anomaly.cTrial η (N^2) Anomaly.equalTwist (2/3) (2/3) ∧
    MagneticBTZ.BH.central (ell L) G3-
      Anomaly.cTrial η (AdS5CFT4.Gauge.Anomaly.adjointDim N) Anomaly.equalTwist (2/3) (2/3)=4*η/3:=by
  rw [true_D3_central μ hg ha hL h10 h5 h3 hr hη N vol flux iib red5 red3,
      Anomaly.equal_cTrial,Anomaly.true_su_central η N hN]
  push_cast
  constructor <;>ring
end Measure
#print axioms surface_volume
#print axioms true_eh_volume
#print axioms Newton_iff
#print axioms true_D3_central
#print axioms true_dictionary
end AdS5CFT4.Gauge.TwistedMagnetic
