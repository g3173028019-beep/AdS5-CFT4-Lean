import AdS5CFT4.Moduli.GlobalKGBoundary
import AdS5CFT4.Protected.GlobalCubicRadialBoundary
import AdS5CFT4.Protected.GlobalCubicAngularIBP
import AdS5CFT4.Protected.GlobalKKZonalResonance
/-! Actual on-shell two-derivative scalar cubic global normalizable
matrix element. The genuine scalar KG radial equations and exact
zero boundary Wronskians give the mass difference. Independent
actual S³ angular gradient integration and complex oscillatory time
first jets give the other original metric terms. The selected local
scalar cubic can have nonzero couplings; the nonextremal resonant
matrix element nevertheless vanishes. Other tensor or exchange
interactions, extremal boundary terms and full stability are separate. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalKKResonance
open Real Filter Set MeasureTheory AdS5CFT4.Moduli.GlobalKG
open AdS5CFT4.Protected.GlobalCylinder (angEigen angularGradient angularTriple actual_angular_IBP)
open scoped Topology Interval

lemma derivative_integrable {L:ℝ}(hL:0<L)(a b c:Label):
 IntervalIntegrable (derivativeDensity L a b c) volume 0 1:=by
 apply ((derivative_ext_cont L a b c).intervalIntegrable (0:ℝ) 1).congr_uIoo
 intro x hx
 rw [uIoo_of_le zero_le_one] at hx
 exact (physical_derivative_extension hL hx.1 hx.2 a b c).symm
lemma potential_integrable {L:ℝ}(hL:0<L)(a b c:Label):
 IntervalIntegrable (fun x=>AdS5CFT4.Moduli.GlobalKG.volume L x*productWave a b c x) volume 0 1:=by
 apply ((potential_ext_cont L a b c).intervalIntegrable (0:ℝ) 1).congr_uIoo
 intro x hx
 rw [uIoo_of_le zero_le_one] at hx
 exact (physical_potential_extension hL hx.1 hx.2 a b c).symm

def derivativeOverlap(L:ℝ)(a b c:Label):ℝ:=∫x in (0:ℝ)..1,derivativeDensity L a b c x

/-- Actual complete radial integration by parts with the literal
endpoint limits. The original physical vertex integral has an L1
certificate and no residual boundary term. -/
theorem measured_mass_factor {L:ℝ}(hL:0<L)(a b c:Label)(hr:frequency c=frequency a+frequency b):
 derivativeOverlap L a b c=massDifference L a b c/2*cubicOverlap L a b c:=by
 have ID:IntervalIntegrable (fun x=>2*derivativeDensity L a b c x-
     massDifference L a b c*(AdS5CFT4.Moduli.GlobalKG.volume L x*productWave a b c x)) volume 0 1:=
   ((derivative_integrable hL a b c).const_mul 2).sub ((potential_integrable hL a b c).const_mul _)
 have E:∀x∈Ioo (0:ℝ) 1,HasDerivAt (radialWronskian L a b c)
  (2*derivativeDensity L a b c x-massDifference L a b c*(AdS5CFT4.Moduli.GlobalKG.volume L x*productWave a b c x)) x:=by
   intro x hx
   apply (actual_product_wronskian hL hx.1 hx.2 a b c hr).congr_deriv
   ring
 have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one E ID
    (flux_at_origin hL a b c) (flux_at_boundary hL a b c)
 rw [sub_self,intervalIntegral.integral_sub ((derivative_integrable hL a b c).const_mul 2)
     ((potential_integrable hL a b c).const_mul _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at H
 change 2*derivativeOverlap L a b c-massDifference L a b c*(∫x in (0:ℝ)..1,AdS5CFT4.Moduli.GlobalKG.volume L x*productWave a b c x)=0 at H
 have J:(∫x in (0:ℝ)..1,AdS5CFT4.Moduli.GlobalKG.volume L x*productWave a b c x)=cubicOverlap L a b c:=by
   unfold cubicOverlap
   apply intervalIntegral.integral_congr
   intro x _
   unfold productWave
   ring
 rw [J] at H
 linear_combination H/2

namespace Time
open Complex
lemma temporal_add(w v s:ℝ):temporal (w+v) s=temporal w s*temporal v s:=by
 unfold temporal
 rw [show (w+v)*s=w*s+v*s by ring,Real.cos_add,Real.sin_add]
 push_cast
 ring_nf <;>simp [Complex.I_sq] <;>ring
lemma unit_temporal(w s:ℝ):star (temporal w s)*temporal w s=1:=by
 unfold temporal
 simp only [star_mul,star_sub,star_neg,Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
 have H:=congrArg (fun a:ℝ=>(a:ℂ)) (Real.sin_sq_add_cos_sq (w*s))
 push_cast at H
 ring_nf at H ⊢
 simp [Complex.I_sq]

theorem exact_time_factor(w v c s:ℝ)(hr:c=w+v):
 temporal w s*temporal v s*star (temporal c s)=1:=by
 rw [hr,←temporal_add,mul_comm]
 exact unit_temporal (w+v) s

/-- The actual time derivative contraction (before the negative
metric coefficient) yields the specified −ω_aω_b at resonance. -/
theorem time_derivative_factor(w v c s:ℝ)(hr:c=w+v):
 deriv (temporal w) s*deriv (temporal v) s*star (temporal c s)= -(w:ℂ)*(v:ℂ):=by
 rw [(temporal_first w s).deriv,(temporal_first v s).deriv]
 calc _=(Complex.I^2)*(w:ℂ)*(v:ℂ)*(temporal w s*temporal v s*star (temporal c s)):=by ring
      _=_:=by rw [exact_time_factor w v c s hr,Complex.I_sq];ring
end Time

/-- Original gradient contraction, with the separately integrated
unit-S³ angular gradient and the time frequency factor. -/
def fullDerivative(L:ℝ)(a b c:Label):ℝ:=
 ∫x in (0:ℝ)..1,
  angularTriple a.l b.l c.l*(radialCurrentCoeff L x*deriv (wave a) x*deriv (wave b) x*wave c x+
   AdS5CFT4.Moduli.GlobalKG.volume L x*(-inverseDiag L x 0)*frequency a*frequency b*productWave a b c x)+
  angularGradient a.l b.l c.l*AdS5CFT4.Moduli.GlobalKG.volume L x*inverseDiag L x 2*productWave a b c x

theorem actual_full_mass_factor {L:ℝ}(hL:0<L)(a b c:Label)(hr:frequency c=frequency a+frequency b):
 fullDerivative L a b c=massDifference L a b c/2*(angularTriple a.l b.l c.l*cubicOverlap L a b c):=by
 have H:fullDerivative L a b c=angularTriple a.l b.l c.l*derivativeOverlap L a b c:=by
   unfold fullDerivative derivativeOverlap
   rw [←intervalIntegral.integral_const_mul]
   apply intervalIntegral.integral_congr
   intro x _
   rw [actual_angular_IBP]
   unfold derivativeDensity
   ring
 rw [H,measured_mass_factor hL a b c hr]
 ring

/-- Selected actual full two-derivative volumetric scalar cubic
coupling on the genuine normalizable zonal sum-frequency resonance.
Both angular and radial selections are derived, not assumed. -/
theorem full_derivative_resonance {L:ℝ}(hL:0<L)(a b c:Label)(v:ℕ)
 (h:a.Δ+b.Δ=c.Δ+2*((v:ℝ)+1))(hr:frequency c=frequency a+frequency b):
 fullDerivative L a b c=0:=by
 have H:=full_zonal_resonance a b c v h L 1 hr
 rw [one_mul] at H
 rw [actual_full_mass_factor hL a b c hr,H,mul_zero]

#print axioms measured_mass_factor
#print axioms Time.time_derivative_factor
#print axioms actual_full_mass_factor
#print axioms full_derivative_resonance
end AdS5CFT4.Protected.GlobalKKResonance
