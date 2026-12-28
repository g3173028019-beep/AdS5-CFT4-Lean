import AdS5CFT4.SUSY.BaryonBPSKappa
import AdS5CFT4.SUSY.BaryonBPSSeed

/-! The selected nonzero local eight-real-dimensional seed
family is transported by the same physical polar rotor appearing
in the original κ equation, with no parameter loss. No claim
of maximality among all superconformal spinors or global atlas. -/
noncomputable section
open Matrix Real
namespace AdS5CFT4.SUSY.IIBSpin.Baryon
open AdS5CFT4.SUSY.BaryonBPS

def localSpinor(θ:ℝ)(u:plusSeed):V32:=spinor θ (seed32 u)
lemma rotor_injective(θ:ℝ):Function.Injective (spinor θ):=by
 intro u v h
 have H:=congrArg (fun w:V32=>polar (cos (θ/2)) (-sin (θ/2)) *ᵥ w) h
 unfold spinor at H
 have unit:cos (θ/2)^2+sin (θ/2)^2=1:=by rw [add_comm];exact sin_sq_add_cos_sq _
 rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,polar_inv _ _ unit,Matrix.one_mulVec,Matrix.one_mulVec] at H
theorem localSpinor_injective(θ:ℝ):Function.Injective (localSpinor θ):=
 (rotor_injective θ).comp seed32_injective
theorem selected_spike{C θ:ℝ}(Cp:0<C)(hp:0<θ)(hπ:θ<π):
 Module.finrank ℝ plusSeed=8 ∧ Function.Injective (localSpinor θ) ∧
 (∀u:plusSeed,kappa (radius C θ) (slope C θ) (electric C θ) (localSpinor θ u)=localSpinor θ u):=by
 refine ⟨seed_parameter_dimension,localSpinor_injective θ,?_⟩
 intro u
 exact real_spike_kappa Cp hp hπ (seed32 u) (seed32_three_constraints u)
#print axioms selected_spike
end AdS5CFT4.SUSY.IIBSpin.Baryon
