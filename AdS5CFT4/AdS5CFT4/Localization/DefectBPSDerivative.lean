import AdS5CFT4.Localization.WilsonSignedBessel
import AdS5CFT4.Localization.DefectResponse
import Mathlib.Analysis.Calculus.Deriv.CompMul
/-! Physical planar circular response at positive coupling, directly
using the genuine entire Bessel shift-series derivative. Keep the
derivative separately from the protected defect Gram elaboration. -/
noncomputable section
open Real Finset
namespace AdS5CFT4.Localization.DefectBPS
open WilsonZeros

lemma shift_positive(n:ℕ){v:ℝ}(V:0≤v):0<shiftBessel n v:=by
  unfold shiftBessel
  have H: (shiftTerm n 0 v) ≤ ∑'k,shiftTerm n k v:=
    (shift_summable n v).le_tsum 0 (fun k _=>by unfold shiftTerm;positivity)
  have P:0<shiftTerm n 0 v:=by simp [shiftTerm];positivity
  exact P.trans_le H

theorem measured_planar_response{x:ℝ}(X:0<x):
    circleResponse (fun y:ℝ=>besselRatio (y/4)) x=
       x/(8*π^2)*shiftBessel 2 (x/4)/shiftBessel 1 (x/4):=by
  have U:0≤x/4:=by positivity
  have E:0<besselRatio (x/4):=by rw [←shift_one];exact shift_positive 1 U
  have H:HasDerivAt (fun y:ℝ=>log (besselRatio y))
    (shiftBessel 2 (x/4)/besselRatio (x/4)) (x/4):=(signed_bessel_deriv (x/4)).log E.ne'
  have F:(fun y:ℝ=>log (besselRatio (y/4)))=((fun y:ℝ=>log (besselRatio y)) <| (1/4:ℝ)*·):=by
    funext y
    congr 2
    ring
  unfold circleResponse
  rw [F,deriv_comp_mul_left (1/4:ℝ) (fun y:ℝ=>log (besselRatio y)) x,smul_eq_mul,show (1/4:ℝ)*x=x/4 by ring,H.deriv,←shift_one]
  ring

#print axioms measured_planar_response
end AdS5CFT4.Localization.DefectBPS
