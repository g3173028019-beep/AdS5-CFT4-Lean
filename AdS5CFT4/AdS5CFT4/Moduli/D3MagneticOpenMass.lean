import AdS5CFT4.Moduli.D3MagneticOpenNSPhase
import AdS5CFT4.Moduli.D3MagneticOpenZeroPoint
import AdS5CFT4.Moduli.CoulombLandauNegativeForm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Selected NS vector polarization with the actual fractional
fermion oscillator and independently regulated zero-point energy.
The standard light-cone open-string mass-shell/GSO prescription
is the remaining physical input. Take the finite-color W decoupling
limit with fixed physical magnetic fields and Coulomb distance. -/
noncomputable section
namespace AdS5CFT4.Moduli.OpenMagnetic
open Real Complex Filter Set
open scoped Topology

def lowestNSOsc(b0 b1:ℝ):ℝ:=1/2-twist b0 b1
def NSvacuum(ν:ℝ):ℝ:= -1/2+ν/2
def NSmass(α M b0 b1:ℝ):ℝ:=
    M^2+(NSvacuum (twist b0 b1)+lowestNSOsc b0 b1)/α

theorem actual_allowed_NS_oscillator (b0 b1:ℝ)(small:twist b0 b1<1/2):
    0<lowestNSOsc b0 b1 ∧
    (phase (lowestNSOsc b0 b1)= -(reflection b0/reflection b1) ∨
     phase (lowestNSOsc b0 b1)= -(reflection (-b0)/reflection (-b1))):=by
  refine ⟨sub_pos.mpr small,?_⟩
  by_cases H:0≤relativeAngle b0 b1
  · right
    apply (actual_NS_fractional (-b0) (-b1) _).mpr
    refine ⟨0,?_⟩
    unfold lowestNSOsc twist
    rw [abs_of_nonneg H,conjugate_angle]
    norm_num
    ring
  · left
    apply (actual_NS_fractional b0 b1 _).mpr
    refine ⟨0,?_⟩
    unfold lowestNSOsc twist
    rw [abs_of_nonpos (le_of_not_ge H)]
    norm_num
    ring

theorem mass_formula(α M b0 b1:ℝ):
    NSmass α M b0 b1=M^2-|relativeAngle b0 b1|/(2*π*α):=by
  unfold NSmass NSvacuum lowestNSOsc twist
  rw [show (-1/2+|relativeAngle b0 b1|/π/2+(1/2-|relativeAngle b0 b1|/π))=
    -|relativeAngle b0 b1|/(2*π) by ring]
  rw [neg_div,neg_div,div_div]
  ring

theorem actual_string_stretch_mass {N:ℕ}{α:ℝ}(ap:0<α)(x:Positions N)(a b:Fin N)
    (β0 β1:ℝ):
    NSmass α (stringTension α*‖branePosition α (x b)-branePosition α (x a)‖) β0 β1=
      massSq (displacement x a b)-|relativeAngle β0 β1|/(2*π*α):=by
  rw [mass_formula,open_string_mass ap x a b,sq_sqrt (show 0≤massSq (displacement x a b) from Finset.sum_nonneg fun i _=>sq_nonneg (displacement x a b i))]

def physicalAngle(α B0 B1:ℝ):ℝ:=relativeAngle (stringScale α*B0) (stringScale α*B1)

theorem physical_angle_jet(B0 B1:ℝ):
    HasDerivAt (fun α=>physicalAngle α B0 B1) (2*π*(B0-B1)) 0:=by
  have D(B:ℝ):HasDerivAt (fun α=>stringScale α*B) (2*π*B) 0:=by
    unfold stringScale
    convert ((hasDerivAt_id (0:ℝ)).const_mul (2*π)).mul_const B using 1
    <;>simp
  have A(B:ℝ):HasDerivAt (fun α=>arctan (stringScale α*B)) (2*π*B) 0:=by
    apply ((Real.hasDerivAt_arctan (stringScale 0*B)).comp 0 (D B)).congr_deriv
    simp [stringScale]
  apply ((A B0).sub (A B1)).congr_deriv
  ring

theorem actual_angle_decouples(B0 B1:ℝ):
    Tendsto (fun α=>|physicalAngle α B0 B1|/(2*π*α)) (𝓝[>]0) (𝓝 |B0-B1|):=by
  have D:HasDerivAt (fun α=>physicalAngle α B0 B1) (2*π*(B0-B1)) 0:=physical_angle_jet B0 B1
  rw [hasDerivAt_iff_tendsto_slope] at D
  have E:Tendsto (fun α=>physicalAngle α B0 B1/α) (𝓝[>]0) (𝓝 (2*π*(B0-B1))):=by
    apply (D.mono_left (nhdsWithin_mono _ (by intro α hα;exact (show 0<α from hα).ne'))).congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with α hp
    simp [slope,physicalAngle,relativeAngle,magneticAngle,stringScale,vsub_eq_sub]
    ring
  have L:=E.abs.div_const (2*π)
  rw [abs_mul,abs_of_pos (by positivity:0<2*π),mul_div_cancel_left₀ _ (by positivity:2*π≠0)] at L
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with α hp
  rw [abs_div,abs_of_pos (show 0<α from hp)]
  ring

theorem actual_NS_small_angle(B0 B1:ℝ):
    ∀ᶠ α in 𝓝[>] (0:ℝ),twist (stringScale α*B0) (stringScale α*B1)<1/2:=by
  have C:ContinuousAt (fun α=>physicalAngle α B0 B1) 0:=(physical_angle_jet B0 B1).continuousAt
  have D:=C.abs.div_const π
  have H:Tendsto (fun α=>|physicalAngle α B0 B1|/π) (𝓝[>]0) (𝓝 0):=by
    simpa [physicalAngle,relativeAngle,magneticAngle,stringScale] using
      D.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  exact H (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))

theorem actual_mass_decoupling(M B0 B1:ℝ):
    Tendsto (fun α=>NSmass α M (stringScale α*B0) (stringScale α*B1)) (𝓝[>]0)
      (𝓝 (M^2-|B0-B1|)):=by
  exact ((actual_angle_decouples B0 B1).const_sub (M^2)).congr (fun α=>(mass_formula α M _ _).symm)

theorem unstable_both_sides(M B0 B1:ℝ)(gap:M^2 < |B0-B1|)
    (e:Fin 1⊕Fin 1≃Fin (1+1)):
    (∀ᶠ α in 𝓝[>] (0:ℝ),twist (stringScale α*B0) (stringScale α*B1)<1/2 ∧
      NSmass α M (stringScale α*B0) (stringScale α*B1)<0) ∧
    ∃ε:ℝ,0<ε ∧ MeasureTheory.Integrable (LandauW.rho (|B0-B1|) ε) ∧
      (∫x:Gauge.Point,LandauW.rho (|B0-B1|) ε x)>0 ∧
      (∫x:Gauge.Point,LandauW.measuredQ4 e (|B0-B1|) M ε x)<0:=by
  have Bp:0 < |B0-B1|:=(sq_nonneg M).trans_lt gap
  constructor
  · filter_upwards [actual_NS_small_angle B0 B1,(actual_mass_decoupling M B0 B1)
      (Iio_mem_nhds (sub_neg.mpr gap))] with α h1 h2
    exact ⟨h1,h2⟩
  · exact LandauW.actual_negative_mode e Bp gap

#print axioms actual_allowed_NS_oscillator
#print axioms actual_angle_decouples
#print axioms unstable_both_sides
end AdS5CFT4.Moduli.OpenMagnetic
