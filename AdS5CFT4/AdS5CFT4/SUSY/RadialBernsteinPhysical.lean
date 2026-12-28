import AdS5CFT4.SUSY.RadialBernsteinNoise
import AdS5CFT4.SUSY.RadialAngularSpinMeasure
/-! Bind finite spectral cutoff estimates to the genuine four-dimensional
CFT long-channel angular projection at the finite radii r(t₀+m h).
The prior physical crossing and positive radial expansion give a summable
reference spin measure. The additional needed energy-gap hypothesis concerns
that measured aggregate including descendants, not individually resolved
primaries of equal spin and energy. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialAngular
open Real Filter Set PositiveCrossing RadialSpectralInverse
open scoped Topology Classical

def spinReference{ι:Type*}(d:ι→AngularDatum)(t₀:ℝ)(j:ℕ)(e:ℝ):ℝ:=
  spinMeasure d j e*exp (-t₀*e)

def measuredAngularSamples{ι:Type*}(d:ι→AngularDatum)(t₀ h:ℝ)(j m:ℕ):ℝ:=
  ∫ θ in (0:ℝ)..π,angularLong d (radialTime (t₀+(m:ℝ)*h)) θ*projectionKernel j θ

theorem actual_reference_samples{ι:Type*}[Countable ι](d:ι→AngularDatum){c:ℝ}(hc:3/4<c)
    (cross:HasSum (fun i=>weight (baseData d i)*kernel (baseData d i).gLow (baseData d i).gHigh) (S2 c))
    (t₀ h:ℝ)(T:0<t₀)(H:0≤h)(j m:ℕ):
    measuredAngularSamples d t₀ h j m=samples (spinReference d t₀ j) h m:=by
  have U:0<t₀+(m:ℝ)*h:=by positivity
  have R:=actual_cells_summable (baseData d) hc cross (radialTime_pos _) (radialTime_lt U)
  unfold measuredAngularSamples
  rw [actual_angular_full_projection d (radialTime_pos _).le j
    (actual_angular_cell_sum d (radialTime_pos _).le R).1,actual_spin_laplace d hc cross U j]
  unfold samples laplace spinReference
  apply tsum_congr
  intro e
  rw [mul_assoc,←exp_add]
  congr 2
  ring

theorem actual_angular_finite_sample_cutoff{ι:Type*}[Countable ι](d:ι→AngularDatum){c:ℝ}(hc:3/4<c)
    (cross:HasSum (fun i=>weight (baseData d i)*kernel (baseData d i).gLow (baseData d i).gHigh) (S2 c))
    (t₀ h:ℝ)(T:0<t₀)(H:0<h)(j:ℕ)(a b:ℝ)(G:a<b)
    (Gap:∀e,a<e→e<b→spinMeasure d j e=0)(n:ℕ)(N:n≠0)
    (data:ℕ→ℝ)(ε:ℝ)(E:0≤ε)(Noise:∀m≤n,‖data m-measuredAngularSamples d t₀ h j m‖≤ε):
    ‖measuredFilter n (threshold h a b) data-cutoffWeight (spinReference d t₀ j) a‖≤
      measuredAngularSamples d t₀ h j 0/(4*(n:ℝ)*transferGap h a b^2)+(3:ℝ)^n*ε:=by
  have L:∀e<0,spinMeasure d j e=0:=fun e he=>spinMeasure_lower d j (by linarith)
  have F:Summable (spinReference d t₀ j):=by
    have K:spinReference d t₀ j=sampleCell (spinMeasure d j) t₀ 1:=by
      funext e
      simp [spinReference,sampleCell]
    rw [K]
    exact sample_summable (spinMeasure d j)
      (spinMeasure_summable d hc cross j) (spinMeasure_nonneg d j) L t₀ T.le 1
  have P:∀e,0≤spinReference d t₀ j e:=fun e=>mul_nonneg (spinMeasure_nonneg d j e) (exp_pos _).le
  have Q:∀e<0,spinReference d t₀ j e=0:=fun e he=>by simp [spinReference,L e he]
  have Z:∀e,a<e→e<b→spinReference d t₀ j e=0:=fun e he hb=>by simp [spinReference,Gap e he hb]
  have V:∀m≤n,‖data m-samples (spinReference d t₀ j) h m‖≤ε:=by
    intro m hm
    rw [←actual_reference_samples d hc cross t₀ h T H.le j m]
    exact Noise m hm
  rw [actual_reference_samples d hc cross t₀ h T H.le j 0]
  exact actual_noisy_cutoff_error (spinReference d t₀ j) F P Q h H a b G Z n N data ε E V

#print axioms actual_reference_samples
#print axioms actual_angular_finite_sample_cutoff
end AdS5CFT4.SUSY.RadialAngular
