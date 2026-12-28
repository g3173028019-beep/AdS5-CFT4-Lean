import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic

/-! # Rational trigonometric primitive at fixed positive constants.
Isolate the real derivative identity from the finite-magnon family and its
integral definitions (which must not be unfolded in derivative elaboration). -/
noncomputable section
namespace AdS5CFT4.Perturbative.FiniteMagnon
open Real

theorem rational_arctan_jet {a b : ℝ} (ha:0<a) (q:ℝ) :
    HasDerivAt (fun x=>Real.arctan (b/a*sin x))
      (a*b*cos q/(a^2+b^2*sin q^2)) q := by
  have ad : a≠0:=ha.ne'
  have D : a^2+b^2*sin q^2>0:=by positivity
  have L : HasDerivAt (fun x=>b/a*sin x) (b/a*cos q) q:=(Real.hasDerivAt_sin q).const_mul _
  have J:=(Real.hasDerivAt_arctan (b/a*sin q)).comp q L
  have e : 1+(b/a*sin q)^2=(a^2+b^2*sin q^2)/a^2:=by field_simp [ad];ring
  have f : (1/(1+(b/a*sin q)^2))*(b/a*cos q)=a*b*cos q/(a^2+b^2*sin q^2):=by
    rw [e]
    field_simp [ad,D.ne']
    ring
  exact J.congr_deriv f

end AdS5CFT4.Perturbative.FiniteMagnon
#print axioms AdS5CFT4.Perturbative.FiniteMagnon.rational_arctan_jet
