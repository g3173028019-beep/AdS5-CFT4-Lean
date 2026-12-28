import AdS5CFT4.Moduli.AcceleratedPairTransverseMass
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Selected genuine normalizable lowest global AdS2 transverse mode.
A real cosine/sine pair suffices for the canonical norm readout.
Boundary coefficients are nonzero at both ends but this does not
supply signals across the finite Poincare patch or an entanglement
theorem. -/
noncomputable section
namespace AdS5CFT4.Moduli.AcceleratedPair
open Real Filter MeasureTheory Set
open scoped Topology Interval
def mode(f:ℝ→ℝ)(τ σ:ℝ):ℝ:=(cos σ)^2*f τ
def tauD(f:ℝ→ℝ)(τ σ:ℝ):ℝ:=(cos σ)^2*f τ
def sigmaD(f:ℝ→ℝ)(τ σ:ℝ):ℝ:= -2*cos σ*sin σ*f τ
def sigmaDD(f:ℝ→ℝ)(τ σ:ℝ):ℝ:=2*((sin σ)^2-(cos σ)^2)*f τ
lemma mode_tau_jet(f g:ℝ→ℝ)(τ σ:ℝ)(H:HasDerivAt f (g τ) τ):
 HasDerivAt (fun t=>mode f t σ) (tauD g τ σ) τ:=H.const_mul _
lemma mode_sigma_jet(f:ℝ→ℝ)(τ σ:ℝ):
 HasDerivAt (mode f τ) (sigmaD f τ σ) σ:=by
 apply (((Real.hasDerivAt_cos σ).fun_pow 2).mul_const (f τ)).congr_deriv
 unfold sigmaD
 norm_num
lemma mode_sigma_D_jet(f:ℝ→ℝ)(τ σ:ℝ):
 HasDerivAt (sigmaD f τ) (sigmaDD f τ σ) σ:=by
 apply ((((Real.hasDerivAt_cos σ).const_mul (-2)).fun_mul (Real.hasDerivAt_sin σ)).mul_const (f τ)).congr_deriv
 unfold sigmaDD
 ring
theorem mode_currents_satisfy{b τ σ:ℝ}(hb:0<b)(hτ:τ∈patch)(hσ:σ∈patch)
 (f g h:ℝ→ℝ)(J:HasDerivAt f (g τ) τ)(K:HasDerivAt g (h τ) τ)(E:h τ= -4*f τ):
 deriv (fun t=>currTau b t σ (mode f t σ) (tauD g t σ)) τ-
 deriv (fun s=>currSigma b τ s (mode f τ s) (sigmaD f τ s)) σ=0:=by
 have A:=actual_massive_reduction hb hτ hσ (mode f) (tauD g) (sigmaD f) (tauD h) (sigmaDD f)
   (mode_tau_jet f g τ σ J) (mode_tau_jet g h τ σ K) (mode_sigma_jet f τ σ) (mode_sigma_D_jet f τ σ)
 have Z:cos σ≠0:=(cos_patch hσ).ne'
 have Q:tauD h τ σ-sigmaDD f τ σ+2/(cos σ)^2*mode f τ σ=0:=by
  unfold tauD sigmaDD mode
  rw [E]
  field_simp [Z]
  linear_combination -2*f τ*Real.sin_sq_add_cos_sq σ
 rw [Q] at A
 exact (mul_eq_zero.mp A).resolve_left (depth_pos hb hτ hσ).ne'
theorem mode_actual_wave{b τ σ:ℝ}(hb:0<b)(hτ:τ∈patch)(hσ:σ∈patch)
 (f g h:ℝ→ℝ)(J:∀t,HasDerivAt f (g t) t)(K:∀t,HasDerivAt g (h t) t)(E:∀t,h t= -4*f t):
 deriv (fun t=>deriv (fun s=>physicalTransverse b (mode f) s σ) t/(depth b t σ)^2) τ-
 deriv (fun s=>deriv (physicalTransverse b (mode f) τ) s/(depth b τ s)^2) σ=0:=by
 have A:∀ᶠ t in 𝓝 τ,(fun t=>currTau b t σ (mode f t σ) (tauD g t σ)) t=
     deriv (fun s=>physicalTransverse b (mode f) s σ) t/(depth b t σ)^2:=by
  filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with t ht
  exact (actual_rescaled_tau hb ht hσ _ _ (mode_tau_jet f g t σ (J t))).symm
 have B:∀ᶠ s in 𝓝 σ,(fun s=>currSigma b τ s (mode f τ s) (sigmaD f τ s)) s=
     deriv (physicalTransverse b (mode f) τ) s/(depth b τ s)^2:=by
  filter_upwards [Ioo_mem_nhds hσ.1 hσ.2] with s hs
  exact (actual_rescaled_sigma hb hτ hs _ _ (mode_sigma_jet f τ s)).symm
 rw [←Filter.EventuallyEq.deriv_eq A,←Filter.EventuallyEq.deriv_eq B]
 exact mode_currents_satisfy hb hτ hσ f g h (J τ) (K τ) (E τ)
def cosGround(t:ℝ):ℝ:=cos (2*t)
def sinGround(t:ℝ):ℝ:=sin (2*t)
def cosGroundD(t:ℝ):ℝ:= -2*sin (2*t)
def sinGroundD(t:ℝ):ℝ:=2*cos (2*t)
theorem cos_ground_jet(t:ℝ):HasDerivAt cosGround (cosGroundD t) t:=by
 apply ((Real.hasDerivAt_cos (2*t)).comp t ((hasDerivAt_id t).const_mul 2)).congr_deriv
 unfold cosGroundD
 ring
theorem sin_ground_jet(t:ℝ):HasDerivAt sinGround (sinGroundD t) t:=by
 apply ((Real.hasDerivAt_sin (2*t)).comp t ((hasDerivAt_id t).const_mul 2)).congr_deriv
 unfold sinGroundD
 ring
theorem cos_D_jet(t:ℝ):HasDerivAt cosGroundD (-4*cosGround t) t:=by
 apply ((sin_ground_jet t).const_mul (-2)).congr_deriv
 unfold sinGroundD cosGround
 ring
theorem sin_D_jet(t:ℝ):HasDerivAt sinGroundD (-4*sinGround t) t:=by
 apply ((cos_ground_jet t).const_mul 2).congr_deriv
 unfold cosGroundD sinGround
 ring
theorem actual_cos_ground{b τ σ:ℝ}(hb:0<b)(hτ:τ∈patch)(hσ:σ∈patch):
 deriv (fun t=>deriv (fun s=>physicalTransverse b (mode cosGround) s σ) t/(depth b t σ)^2) τ-
 deriv (fun s=>deriv (physicalTransverse b (mode cosGround) τ) s/(depth b τ s)^2) σ=0:=
 mode_actual_wave hb hτ hσ cosGround cosGroundD (fun t=>-4*cosGround t) cos_ground_jet cos_D_jet (fun _=>rfl)
theorem actual_sin_ground{b τ σ:ℝ}(hb:0<b)(hτ:τ∈patch)(hσ:σ∈patch):
 deriv (fun t=>deriv (fun s=>physicalTransverse b (mode sinGround) s σ) t/(depth b t σ)^2) τ-
 deriv (fun s=>deriv (physicalTransverse b (mode sinGround) τ) s/(depth b τ s)^2) σ=0:=
 mode_actual_wave hb hτ hσ sinGround sinGroundD (fun t=>-4*sinGround t) sin_ground_jet sin_D_jet (fun _=>rfl)
theorem actual_boundary_amplitude(f:ℝ→ℝ)(τ:ℝ){σ:ℝ}(hσ:σ∈patch):
 mode f τ σ/(cos σ)^2=f τ:=by unfold mode;field_simp [(cos_patch hσ).ne']
theorem actual_pair_current(τ σ:ℝ):
 mode cosGround τ σ*tauD sinGroundD τ σ-tauD cosGroundD τ σ*mode sinGround τ σ=2*(cos σ)^4:=by
 unfold mode tauD cosGround sinGround cosGroundD sinGroundD
 linear_combination 2*(cos σ)^4*Real.sin_sq_add_cos_sq (2*τ)
def normPrim(s:ℝ):ℝ:=3*s/8+sin (2*s)/4+sin (4*s)/32
lemma norm_prim_jet(s:ℝ):HasDerivAt normPrim ((cos s)^4) s:=by
 have A:HasDerivAt (fun x:ℝ=>3*x/8) (3/8) s:=by
  convert (((hasDerivAt_id s).const_mul 3).div_const 8) using 1 <;>norm_num
 have B:=((Real.hasDerivAt_sin (2*s)).comp s ((hasDerivAt_id s).const_mul 2)).div_const 4
 have C:=((Real.hasDerivAt_sin (4*s)).comp s ((hasDerivAt_id s).const_mul 4)).div_const 32
 apply ((A.add B).add C).congr_deriv
 simp
 rw [show 4*s=2*(2*s) by ring]
 simp only [Real.cos_two_mul]
 ring
theorem actual_spatial_norm:(∫s in -(π/2)..(π/2),(cos s)^4)=3*π/8:=by
 have C:Continuous normPrim:=by unfold normPrim;fun_prop
 have D:Continuous (fun s:ℝ=>(cos s)^4):=by fun_prop
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith [pi_pos])
   C.continuousOn (fun s _=>norm_prim_jet s) (D.intervalIntegrable _ _)]
 unfold normPrim
 have E:2*(π/2)=π:=by ring
 have F:4*(π/2)=2*π:=by ring
 have G:2*(-(π/2))= -π:=by ring
 have H:4*(-(π/2))= -(2*π):=by ring
 rw [E,F,G,H]
 simp
 ring
#print axioms actual_cos_ground
#print axioms actual_sin_ground
#print axioms actual_spatial_norm
end AdS5CFT4.Moduli.AcceleratedPair
