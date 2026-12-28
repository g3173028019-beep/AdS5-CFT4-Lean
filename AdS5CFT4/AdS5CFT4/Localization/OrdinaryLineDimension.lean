import AdS5CFT4.Localization.OrdinaryLineImageGreen
import AdS5CFT4.Localization.OrdinaryLineSphereMeasure
/-! Actual ordinary Wilson line leading nonlocal strong-coupling
two-point logarithm. The one-contraction worldsheet rule and
identification of the selected sphere harmonic with the defect
insertion are physical inputs (BG-T 1903.04365 §3, §4.1). The
constant-mode average, boundary Green, and derivative coefficient
are independently measured here. No full quantum sigma model
or higher loop term is inferred. -/
noncomputable section
open Real MeasureTheory
namespace AdS5CFT4.Localization.OrdinaryLine
open AdS5CFT4.Protected.RoundFive

def strength (a x:ℝ):ℝ:=2*π*a*flat x 0 0
def localPair(k:ℕ)(a x:ℝ)(s:S):ℝ:=normIntegrand k s+strength a x*gradIntegrand k s
def measuredPair(k:ℕ)(a x:ℝ):ℝ:=(∫s:S,localPair k a x s ∂angular)/normIntegral k
theorem strength_log(a x:ℝ):strength a x= -a*log (x^2):=by
  rw [strength,flat_boundary]
  field_simp [pi_ne_zero]
  <;>ring

theorem measured_L1(k:ℕ)(a x:ℝ):Integrable (localPair (k+1) a x) angular:=
  (norm_L1 (k+1)).add ((grad_L1 k).const_mul _)

theorem normalized_log(k:ℕ)(a x:ℝ):
    measuredPair (k+1) a x=1-a*((k:ℝ)+1)*((k:ℝ)+5)*log (x^2):=by
  unfold measuredPair localPair
  rw [integral_add (norm_L1 (k+1)) ((grad_L1 k).const_mul _),integral_const_mul]
  change (normIntegral (k+1)+strength a x*gradIntegral (k+1))/normIntegral (k+1)=_
  rw [measured_gradient,strength_log]
  field_simp [(norm_pos _).ne']
  <;>ring

/-- Boundary conformal two-point power with leading dimension
coefficient k(k+4) and inverse tension a=1/√lam. -/
def modelPower(k:ℕ)(a x:ℝ):ℝ:=exp (-a*(k:ℝ)*((k:ℝ)+4)*log (x^2))
theorem dimension_jet(k:ℕ)(x:ℝ):HasDerivAt (fun a=>modelPower (k+1) a x)
    (-((k:ℝ)+1)*((k:ℝ)+5)*log (x^2)) 0:=by
  let c:ℝ:=-((k:ℝ)+1)*((k:ℝ)+5)*log (x^2)
  have H:HasDerivAt (fun a:ℝ=>exp (c*a)) c 0:=by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul c).exp
  have E:(fun a:ℝ=>modelPower (k+1) a x)=fun a=>exp (c*a):=by
    funext a
    unfold modelPower c
    congr 1
    push_cast;ring
  rw [E]
  exact H

theorem exact_first_order(k:ℕ)(a x:ℝ):
    measuredPair (k+1) a x=1+a*deriv (fun t=>modelPower (k+1) t x) 0:=by
  rw [normalized_log,(dimension_jet k x).deriv]
  ring

theorem physical_leading{lam x:ℝ}(L:0<lam)(k:ℕ):
    measuredPair (k+1) (1/sqrt lam) x =
    1-(((k+1:ℕ):ℝ)*((k+1:ℕ):ℝ)+4*((k+1:ℕ):ℝ))/sqrt lam*log (x^2):=by
  rw [normalized_log]
  push_cast
  ring

#print axioms measured_L1
#print axioms normalized_log
#print axioms exact_first_order
#print axioms physical_leading
end AdS5CFT4.Localization.OrdinaryLine
