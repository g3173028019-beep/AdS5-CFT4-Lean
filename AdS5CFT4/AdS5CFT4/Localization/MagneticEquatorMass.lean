import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
/-! # Genuine minuscule equatorial cosh factor
For a crossing root of magnetic difference one, the two sinh factors
at imaginary half-period become cosh. Their positive square root is the
actual factor in the round sphere equatorial determinant (GOP 6.70). -/
open Real
noncomputable section
namespace AdS5CFT4.Localization.MagneticEquatorMass

def equator (y m:ℝ) :=
  sqrt (cosh (π*(y+m))*cosh (π*(y-m)))/cosh (π*y)
def lg (y m:ℝ) :=
  (log (cosh (π*(y+m)))+log (cosh (π*(y-m))))/2-log (cosh (π*y))
def ls (y m:ℝ) := π*(sinh (π*(y+m))/cosh (π*(y+m))-sinh (π*(y-m))/cosh (π*(y-m)))/2
def lc (y m:ℝ) := π^2*(1/(cosh (π*(y+m)))^2+1/(cosh (π*(y-m)))^2)/2

theorem physical_log (y m:ℝ) : log (equator y m)=lg y m := by
  have A:=cosh_pos (π*(y+m))
  have B:=cosh_pos (π*(y-m))
  have C:=cosh_pos (π*y)
  unfold equator lg
  rw [log_div (sqrt_pos.2 (mul_pos A B)).ne' C.ne',log_sqrt (mul_nonneg A.le B.le),log_mul A.ne' B.ne']

theorem log_first(y m:ℝ):HasDerivAt (lg y) (ls y m) m:=by
  have A := ((hasDerivAt_id' m).const_add y).const_mul π
  have B := ((hasDerivAt_id' m).const_sub y).const_mul π
  have D:=((((A.cosh).log (cosh_pos _).ne').add ((B.cosh).log (cosh_pos _).ne')).div_const 2).sub_const (log (cosh (π*y)))
  apply D.congr_deriv
  unfold ls;ring

theorem ratio_deriv(x:ℝ):HasDerivAt (fun z:ℝ ↦sinh z/cosh z) (1/(cosh x)^2) x:=by
  have D:=(hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne'
  apply D.congr_deriv
  rw [←pow_two,←pow_two,cosh_sq_sub_sinh_sq]
  <;> ring
theorem log_second(y m:ℝ):HasDerivAt (ls y) (lc y m) m:=by
  have A := ((hasDerivAt_id' m).const_add y).const_mul π
  have B := ((hasDerivAt_id' m).const_sub y).const_mul π
  have D:=((((ratio_deriv (π*(y+m))).comp m A).sub ((ratio_deriv (π*(y-m))).comp m B)).const_mul π).div_const 2
  apply D.congr_deriv
  unfold lc;ring
theorem curvature_bound(y m:ℝ):0≤lc y m ∧ lc y m≤π^2:=by
  refine ⟨by unfold lc;positivity,?_⟩
  have A:=one_le_cosh (π*(y+m))
  have B:=one_le_cosh (π*(y-m))
  have C:1/(cosh (π*(y+m)))^2≤1:= (div_le_one (by positivity)).2 (one_le_pow₀ A)
  have D:1/(cosh (π*(y-m)))^2≤1:= (div_le_one (by positivity)).2 (one_le_pow₀ B)
  unfold lc
  nlinarith [mul_nonneg (sq_nonneg π) (sub_nonneg.mpr C),mul_nonneg (sq_nonneg π) (sub_nonneg.mpr D)]
theorem equator_hessian(y:ℝ): deriv (deriv (fun m↦log (equator y m))) 0=
    π^2/(cosh (π*y))^2 := by
  have E:deriv (fun m↦log (equator y m))=ls y:=by
    funext m
    simp_rw [physical_log,(log_first y m).deriv]
  rw [E,(log_second y 0).deriv,lc]
  simp <;> ring
#print axioms physical_log
#print axioms equator_hessian
end AdS5CFT4.Localization.MagneticEquatorMass
