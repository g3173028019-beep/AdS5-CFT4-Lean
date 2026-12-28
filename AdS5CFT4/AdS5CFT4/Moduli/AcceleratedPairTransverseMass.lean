import AdS5CFT4.Moduli.AcceleratedPairTransverseHessian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
/-! Canonical orthogonal fluctuation Y=zφ. The original rank-one NG
Hessian is proportional to z⁻²[(∂τY)²−(∂σY)²]. Both currents and
their genuine derivatives reduce to the AdS2 massive scalar with
m²L²=2; no coupled longitudinal or internal fluctuation assertion. -/
noncomputable section
namespace AdS5CFT4.Moduli.AcceleratedPair
open Real Set
def depth(b τ σ:ℝ):ℝ:=b*cos σ/cos τ
lemma depth_pos{b τ σ:ℝ}(hb:0<b)(hτ:τ∈patch)(hσ:σ∈patch):
 0<depth b τ σ:=height_positive hb hτ hσ
theorem depth_tau_jet{b τ σ:ℝ}(hτ:τ∈patch):
 HasDerivAt (fun t=>depth b t σ) (depth b τ σ*tan τ) τ:=by
 have T:cos τ≠0:=(cos_patch hτ).ne'
 apply ((hasDerivAt_const τ (b*cos σ)).div (Real.hasDerivAt_cos τ) T).congr_deriv
 unfold depth
 rw [Real.tan_eq_sin_div_cos]
 field_simp [T]
 <;>ring
theorem depth_sigma_jet{b τ σ:ℝ}(hσ:σ∈patch):
 HasDerivAt (depth b τ) (-depth b τ σ*tan σ) σ:=by
 have S:cos σ≠0:=(cos_patch hσ).ne'
 apply (((Real.hasDerivAt_cos σ).const_mul b).div_const (cos τ)).congr_deriv
 unfold depth
 rw [Real.tan_eq_sin_div_cos]
 field_simp [S]
 <;>ring
def physicalTransverse(b:ℝ)(φ:ℝ→ℝ→ℝ)(τ σ:ℝ):ℝ:=depth b τ σ*φ τ σ
def currTau(b τ σ value dτ:ℝ):ℝ:=(dτ+tan τ*value)/depth b τ σ
def currSigma(b τ σ value dσ:ℝ):ℝ:=(dσ-tan σ*value)/depth b τ σ
theorem actual_rescaled_tau{b τ σ:ℝ}(hb:0<b)(hτ:τ∈patch)(hσ:σ∈patch)
 (φ:ℝ→ℝ→ℝ)(dτ:ℝ)(J:HasDerivAt (fun t=>φ t σ) dτ τ):
 deriv (fun t=>physicalTransverse b φ t σ) τ/(depth b τ σ)^2=
 currTau b τ σ (φ τ σ) dτ:=by
 have E:=((depth_tau_jet (b:=b) (σ:=σ) hτ).fun_mul J).deriv
 unfold physicalTransverse currTau
 rw [E]
 field_simp [(depth_pos hb hτ hσ).ne']
 <;>ring
theorem actual_rescaled_sigma{b τ σ:ℝ}(hb:0<b)(hτ:τ∈patch)(hσ:σ∈patch)
 (φ:ℝ→ℝ→ℝ)(dσ:ℝ)(J:HasDerivAt (φ τ) dσ σ):
 deriv (physicalTransverse b φ τ) σ/(depth b τ σ)^2=
 currSigma b τ σ (φ τ σ) dσ:=by
 have E:=((depth_sigma_jet (b:=b) (τ:=τ) hσ).fun_mul J).deriv
 unfold physicalTransverse currSigma
 rw [E]
 field_simp [(depth_pos hb hτ hσ).ne']
 <;>ring
lemma tan_square_gap{t:ℝ}(h:t∈patch):1/(cos t)^2-(tan t)^2=1:=by
 rw [Real.tan_eq_sin_div_cos]
 field_simp [(cos_patch h).ne']
 linear_combination -Real.sin_sq_add_cos_sq t
theorem actual_tau_current_jet{b τ σ:ℝ}(hb:0<b)(hτ:τ∈patch)(hσ:σ∈patch)
 (f df ddf:ℝ→ℝ)(J:HasDerivAt f (df τ) τ)(K:HasDerivAt df (ddf τ) τ):
 HasDerivAt (fun t=>currTau b t σ (f t) (df t)) ((ddf τ+f τ)/depth b τ σ) τ:=by
 have D:=depth_tau_jet (b:=b) (σ:=σ) hτ
 have N:depth b τ σ≠0:=(depth_pos hb hτ hσ).ne'
 have A:=K.fun_add ((Real.hasDerivAt_tan (cos_patch hτ).ne').fun_mul J)
 apply (A.div D N).congr_deriv
 have Q:1/(cos τ)^2=1+(tan τ)^2:=by linarith [tan_square_gap hτ]
 rw [Q]
 field_simp [N]
 <;>ring
theorem actual_sigma_current_jet{b τ σ:ℝ}(hb:0<b)(hτ:τ∈patch)(hσ:σ∈patch)
 (f df ddf:ℝ→ℝ)(J:HasDerivAt f (df σ) σ)(K:HasDerivAt df (ddf σ) σ):
 HasDerivAt (fun s=>currSigma b τ s (f s) (df s)) ((ddf σ-(1+2*(tan σ)^2)*f σ)/depth b τ σ) σ:=by
 have D:=depth_sigma_jet (b:=b) (τ:=τ) hσ
 have N:depth b τ σ≠0:=(depth_pos hb hτ hσ).ne'
 have A:=K.fun_sub ((Real.hasDerivAt_tan (cos_patch hσ).ne').fun_mul J)
 apply (A.div D N).congr_deriv
 have Q:1/(cos σ)^2=1+(tan σ)^2:=by linarith [tan_square_gap hσ]
 rw [Q]
 field_simp [N]
 <;>ring
theorem actual_massive_reduction{b τ σ:ℝ}(hb:0<b)(hτ:τ∈patch)(hσ:σ∈patch)
 (φ dτ dσ ddτ ddσ:ℝ→ℝ→ℝ)
 (jt:HasDerivAt (fun t=>φ t σ) (dτ τ σ) τ)(jtt:HasDerivAt (fun t=>dτ t σ) (ddτ τ σ) τ)
 (js:HasDerivAt (φ τ) (dσ τ σ) σ)(jss:HasDerivAt (dσ τ) (ddσ τ σ) σ):
 depth b τ σ*(deriv (fun t=>currTau b t σ (φ t σ) (dτ t σ)) τ-
  deriv (fun s=>currSigma b τ s (φ τ s) (dσ τ s)) σ)=
   ddτ τ σ-ddσ τ σ+2/(cos σ)^2*φ τ σ:=by
 rw [(actual_tau_current_jet hb hτ hσ (fun t=>φ t σ) (fun t=>dτ t σ) (fun t=>ddτ t σ) jt jtt).deriv,
     (actual_sigma_current_jet hb hτ hσ (φ τ) (dσ τ) (ddσ τ) js jss).deriv]
 have N:depth b τ σ≠0:=(depth_pos hb hτ hσ).ne'
 have E:1+(tan σ)^2=1/(cos σ)^2:=by linarith [tan_square_gap hσ]
 rw [show 1+2*(tan σ)^2=2*(1+(tan σ)^2)-1 by ring,E]
 field_simp [N,(cos_patch hσ).ne']
 <;>ring
#print axioms actual_rescaled_tau
#print axioms actual_rescaled_sigma
#print axioms actual_massive_reduction
end AdS5CFT4.Moduli.AcceleratedPair
