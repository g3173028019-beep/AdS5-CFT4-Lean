import AdS5CFT4.SUSY.JanusRotor
import AdS5CFT4.SUSY.JanusHalfAngleJet
/-! Analytic coordinate derivative via an independent scalar
half-angle Jacobian and the measured actual matrix read. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.Janus
open Matrix
theorem actual_seed_deriv(ψ:ℝ→ℝ)(y d:ℝ)(H:HasDerivAt ψ d y)(v:V32)(ch:chirality*ᵥ v=v)(q:S32):
 HasDerivAt (fun x=>(seed (ψ x) v) q) ((d/2:ℝ) • ((wallVolume*ᵥ seed (ψ y) v) q:ℂ)) y:=by
 have A:=actual_half_angle ψ H (v q) ((B0*ᵥ v) q)
 have F:(fun x=>(seed (ψ x) v) q)=(fun x=>Real.cos (ψ x/2) • v q-Real.sin (ψ x/2) • ((B0*ᵥ v) q)):=by
  funext x
  rw [seed_read,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply]
 have E:=congrFun (seed_rhs (ψ y) d v ch) q
 simp only [Pi.sub_apply,Pi.smul_apply] at E
 rw [F,E]
 exact A
#print axioms actual_seed_deriv
end AdS5CFT4.SUSY.IIBSpin.Janus
