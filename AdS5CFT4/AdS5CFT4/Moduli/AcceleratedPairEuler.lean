import AdS5CFT4.Moduli.AcceleratedPairGeometry
/-! Actual NG Euler densities in the regular conformal chart.
For a positive Lorentzian induced matrix the factor sqrt(-det g)g⁻¹
is exactly diag(-1,1); therefore the target conformal warp derivative
and both actual coordinate current divergences are retained. -/
noncomputable section
namespace AdS5CFT4.Moduli.AcceleratedPair
open Real Matrix Set
def tauFlux(b τ σ:ℝ):V:=fun i=>tauTangent b τ σ i/(embed b τ σ 2)^2
def sigmaFlux(b τ σ:ℝ):V:=fun i=>sigmaTangent b τ σ i/(embed b τ σ 2)^2
def tauFluxForm(b τ σ:ℝ):V:=
 ![1/(b*(cos σ)^2),sin σ*sin τ/(b*(cos σ)^2),sin τ/(b*cos σ)]
def sigmaFluxForm(b τ σ:ℝ):V:=
 ![0,cos τ/(b*cos σ),-sin σ*cos τ/(b*(cos σ)^2)]
theorem actual_tau_flux{b τ σ:ℝ}(hb:0<b)(hτ:τ∈patch)(hσ:σ∈patch):
 tauFlux b τ σ=tauFluxForm b τ σ:=by
 have T:cos τ≠0:=(cos_patch hτ).ne'
 have S:cos σ≠0:=(cos_patch hσ).ne'
 funext i
 fin_cases i <;>simp [tauFlux,tauFluxForm,tauTangent,embed] <;>
 field_simp [T,S,hb.ne'] <;>ring
theorem actual_sigma_flux{b τ σ:ℝ}(hb:0<b)(hτ:τ∈patch)(hσ:σ∈patch):
 sigmaFlux b τ σ=sigmaFluxForm b τ σ:=by
 have T:cos τ≠0:=(cos_patch hτ).ne'
 have S:cos σ≠0:=(cos_patch hσ).ne'
 funext i
 fin_cases i <;>simp [sigmaFlux,sigmaFluxForm,sigmaTangent,embed] <;>
 field_simp [T,S,hb.ne'] <;>ring
def tauDiv(b τ σ:ℝ):V:=![0,sin σ*cos τ/(b*(cos σ)^2),cos τ/(b*cos σ)]
def sigmaDiv(b τ σ:ℝ):V:=
 ![0,sin σ*cos τ/(b*(cos σ)^2),-cos τ*((cos σ)^2+2*(sin σ)^2)/(b*(cos σ)^3)]
theorem tau_form_jet(b τ σ:ℝ)(i:Fin 3):
 HasDerivAt (fun t=>tauFluxForm b t σ i) (tauDiv b τ σ i) τ:=by
 fin_cases i
 · exact hasDerivAt_const τ _
 · exact ((Real.hasDerivAt_sin τ).const_mul (sin σ)).div_const _
 · exact (Real.hasDerivAt_sin τ).div_const _
theorem sigma_form_jet{b τ σ:ℝ}(hb:0<b)(hσ:σ∈patch)(i:Fin 3):
 HasDerivAt (fun s=>sigmaFluxForm b τ s i) (sigmaDiv b τ σ i) σ:=by
 have S:cos σ≠0:=(cos_patch hσ).ne'
 have C:=Real.hasDerivAt_cos σ
 have N:b*cos σ≠0:=mul_ne_zero hb.ne' S
 have N2:b*(cos σ)^2≠0:=mul_ne_zero hb.ne' (pow_ne_zero _ S)
 fin_cases i
 · exact hasDerivAt_const σ _
 · apply ((hasDerivAt_const σ (cos τ)).div (C.const_mul b) N).congr_deriv
   change _=sin σ*cos τ/(b*(cos σ)^2)
   field_simp [hb.ne',S]
   <;>ring
 · have A:=((Real.hasDerivAt_sin σ).neg.mul_const (cos τ))
   have B:=(C.fun_pow 2).const_mul b
   apply (A.div B N2).congr_deriv
   change _= -cos τ*((cos σ)^2+2*(sin σ)^2)/(b*(cos σ)^3)
   simp only [Nat.reduceSub,Nat.cast_ofNat,pow_one,Pi.neg_apply]
   field_simp [hb.ne',S]
   <;>ring
theorem actual_tau_flux_jet{b τ σ:ℝ}(hb:0<b)(hτ:τ∈patch)(hσ:σ∈patch)(i:Fin 3):
 HasDerivAt (fun t=>tauFlux b t σ i) (tauDiv b τ σ i) τ:=by
 apply (tau_form_jet b τ σ i).congr_of_eventuallyEq
 filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with t ht
 exact congrFun (actual_tau_flux hb ht hσ) i
theorem actual_sigma_flux_jet{b τ σ:ℝ}(hb:0<b)(hτ:τ∈patch)(hσ:σ∈patch)(i:Fin 3):
 HasDerivAt (fun s=>sigmaFlux b τ s i) (sigmaDiv b τ σ i) σ:=by
 apply (sigma_form_jet hb hσ i).congr_of_eventuallyEq
 filter_upwards [Ioo_mem_nhds hσ.1 hσ.2] with s hs
 exact congrFun (actual_sigma_flux hb hτ hs) i
def warpForce(b τ σ:ℝ):V:=
 ![0,0,(mDot (sigmaTangent b τ σ) (sigmaTangent b τ σ)-
            mDot (tauTangent b τ σ) (tauTangent b τ σ))/(embed b τ σ 2)^3]
theorem actual_warp_force{b τ σ:ℝ}(hb:0<b)(hτ:τ∈patch)(hσ:σ∈patch):
 warpForce b τ σ=![0,0,2*cos τ/(b*(cos σ)^3)]:=by
 have T:cos τ≠0:=(cos_patch hτ).ne'
 have S:cos σ≠0:=(cos_patch hσ).ne'
 unfold warpForce
 rw [tangent_ss _ _ _ hτ,tangent_tt _ _ _ hτ]
 funext i
 fin_cases i <;>simp [embed] <;>field_simp [T,S,hb.ne'] <;>ring
theorem original_NG_residual{b τ σ:ℝ}(hb:0<b)(hτ:τ∈patch)(hσ:σ∈patch)(i:Fin 3):
 tauDiv b τ σ i-sigmaDiv b τ σ i-warpForce b τ σ i=0:=by
 have S:cos σ≠0:=(cos_patch hσ).ne'
 rw [actual_warp_force hb hτ hσ]
 fin_cases i <;>simp [tauDiv,sigmaDiv]
 field_simp [S,hb.ne']
 linear_combination (2*cos τ)*Real.sin_sq_add_cos_sq σ
theorem actual_original_euler{b τ σ:ℝ}(hb:0<b)(hτ:τ∈patch)(hσ:σ∈patch)(i:Fin 3):
 deriv (fun t=>tauFlux b t σ i) τ-deriv (fun s=>sigmaFlux b τ s i) σ-warpForce b τ σ i=0:=by
 rw [(actual_tau_flux_jet hb hτ hσ i).deriv,(actual_sigma_flux_jet hb hτ hσ i).deriv]
 exact original_NG_residual hb hτ hσ i
#print axioms actual_tau_flux_jet
#print axioms actual_sigma_flux_jet
#print axioms actual_original_euler
end AdS5CFT4.Moduli.AcceleratedPair
