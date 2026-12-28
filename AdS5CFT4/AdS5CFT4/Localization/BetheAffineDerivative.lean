import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
/-! Affine directional restriction of a genuine holomorphic scalar
derivative. Keep this small calculus proof independent of elliptic
theta elaboration. -/
noncomputable section
namespace AdS5CFT4.Localization.TwistedBethe
theorem affine_chain (f:ℂ→ℂ)(z d v:ℂ)(H:HasDerivAt f d z):
    HasDerivAt (fun t:ℂ↦f (z+t*v)) (d*v) 0:=by
  have E:HasDerivAt (fun t:ℂ↦z+t*v) v 0:=by
    simpa only [id_eq,one_mul] using (((hasDerivAt_id' (0:ℂ)).mul_const v).const_add z)
  have H':HasDerivAt f d (z+0*v):=by simpa only [zero_mul,add_zero] using H
  have G:=HasDerivAt.comp (𝕜:=ℂ) (x:=0) H' E
  exact G
end AdS5CFT4.Localization.TwistedBethe
