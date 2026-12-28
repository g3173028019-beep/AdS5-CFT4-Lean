import AdS5CFT4.Protected.BoundaryPhotonRenormalized
import AdS5CFT4.Protected.KKVectorSourceUnit
import AdS5CFT4.Protected.RCurrentNormalization

/-! Classical large-N mixed boundary condition for a weakly
gauged selected anomaly-free Cartan R-current. A boundary
Maxwell term ρ F²/4 (ρ=1/e²) adds the inverse propagator q²ρ.
The bulk term's nonlocal log and absolute coefficient follow
from the original radial renormalized action. Boundary photon
loops, full interacting dynamical gauging and UV completion
not claimed. The Landau pole is the selected quadratic kernel. -/
noncomputable section
namespace AdS5CFT4.Protected.BoundaryPhoton
open Real Filter
open scoped Topology BigOperators

def kernel(ρ C μ q:ℝ):ℝ:=ρ+C*log (μ/q)
def mixedAction(ρ C μ q J A:ℝ):ℝ:=q^2/2*kernel ρ C μ q*A^2-J*A
lemma mixedAction_jet(ρ C μ q J A:ℝ):HasDerivAt (mixedAction ρ C μ q J) (q^2*kernel ρ C μ q*A-J) A:=by
  unfold mixedAction
  convert ((hasDerivAt_pow 2 A).const_mul (q^2/2*kernel ρ C μ q)).sub ((hasDerivAt_id A).const_mul J) using 1
  · funext x;simp [Pi.sub_apply,mul_comm J x]
  · ring

theorem actual_mixed_boundary(ρ C μ q J A:ℝ):deriv (mixedAction ρ C μ q J) A=0↔q^2*kernel ρ C μ q*A=J:=by
  rw [(mixedAction_jet ρ C μ q J A).deriv,sub_eq_zero]
lemma inducedAction_limit(ρ C μ q A:ℝ)(hμ:0<μ)(hq:0<q):
    Tendsto (fun ε:ℝ=>A^2*renormalizedAction C μ q ε+q^2/2*ρ*A^2) (𝓝[>] 0) (𝓝 (mixedAction ρ C μ q 0 A)):=by
  have H:=((actual_action_limit C μ q hμ hq).const_mul (A^2)).add_const (q^2/2*ρ*A^2)
  convert H using 1
  unfold mixedAction kernel;ring

def runInverse(ρ C μ μ':ℝ):ℝ:=ρ-C*log (μ'/μ)
theorem actual_scheme_independent(ρ C μ μ' q:ℝ)(hμ:0<μ)(hμ':0<μ')(hq:0<q):
    kernel (runInverse ρ C μ μ') C μ' q=kernel ρ C μ q:=by
  unfold kernel runInverse
  rw [log_div hμ'.ne' hμ.ne',log_div hμ'.ne' hq.ne',log_div hμ.ne' hq.ne'];ring

def rhoFlow(ρ₀ C t₀ t:ℝ):ℝ:=ρ₀-C*(t-t₀)
lemma actual_rho_beta(ρ C t₀ t:ℝ):HasDerivAt (rhoFlow ρ C t₀) (-C) t:=by
  unfold rhoFlow
  convert (((hasDerivAt_id t).sub_const t₀).const_mul C).const_sub ρ using 1 <;> simp
lemma actual_flow_scale(ρ C t₀ t:ℝ):rhoFlow ρ C t₀ t=runInverse ρ C (exp t₀) (exp t):=by
  unfold rhoFlow runInverse;rw [log_div (exp_ne_zero _) (exp_ne_zero _),log_exp,log_exp]

def chargeFlow(ρ C t₀ t:ℝ):ℝ:=(sqrt (rhoFlow ρ C t₀ t))⁻¹
theorem actual_beta(ρ C t₀ t:ℝ)(h:0<rhoFlow ρ C t₀ t):HasDerivAt (chargeFlow ρ C t₀) (C/2*(chargeFlow ρ C t₀ t)^3) t:=by
  have H:=((actual_rho_beta ρ C t₀ t).sqrt h.ne').inv (sqrt_pos.mpr h).ne'
  convert H using 1
  · rfl
  · unfold chargeFlow
    field_simp [(sqrt_pos.mpr h).ne'] <;> ring

def pole(ρ C μ:ℝ):ℝ:=μ*exp (ρ/C)
theorem actual_Landau_pole(ρ C μ q:ℝ)(hρ:0<ρ)(hC:0<C)(hμ:0<μ)(hq:0<q):
    kernel ρ C μ q=0↔q=pole ρ C μ:=by
  unfold kernel pole
  rw [log_div hμ.ne' hq.ne']
  constructor
  · intro H
    have K:log q=log μ+ρ/C:=by field_simp [hC.ne'];linarith
    rw [←exp_log hq,K,exp_add,exp_log hμ]
  · rintro rfl
    rw [log_mul hμ.ne' (exp_ne_zero _),log_exp];field_simp [hC.ne'];ring
lemma pole_above_reference(ρ C μ:ℝ)(hρ:0<ρ)(hC:0<C)(hμ:0<μ):μ<pole ρ C μ:=by
  unfold pole
  calc μ=μ*1:=by ring
       _<μ*exp (ρ/C):=mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.mpr (div_pos hρ hC)) hμ
lemma kernel_order(ρ C μ q:ℝ)(hC:0<C)(hμ:0<μ)(hq:0<q):
    0<kernel ρ C μ q ↔ q<pole ρ C μ:=by
  unfold kernel pole
  have H:0<μ*exp (ρ/C):=by positivity
  rw [←Real.log_lt_log_iff hq H,log_mul hμ.ne' (exp_ne_zero _),log_exp,log_div hμ.ne' hq.ne']
  constructor <;> intro J
  · have K:(log q-log μ)*C<ρ:=by linarith
    linarith [(lt_div_iff₀ hC).mpr K]
  · have K:log q-log μ<ρ/C:=by linarith
    have Z: (log q-log μ)*C<ρ:=(lt_div_iff₀ hC).mp K
    linarith

/-- The selected SO(2) generator's four Weyl charges cancel
both cubic and mixed gravitational U(1) anomalies. This is not
an all-sector statement about gauging the entire R-symmetry. -/
theorem selected_charge_anomaly_free:
    (∑i:Fin 4,Witten.RCurrent.charge i)=0 ∧ (∑i:Fin 4,(Witten.RCurrent.charge i)^3)=0:=by
  norm_num [Witten.RCurrent.charge,Fin.sum_univ_four]

theorem free_R_current_running(N:ℕ):
    (π^2/6)*Witten.RCurrent.freeCJ (N^2-1)=((N^2-1:ℕ):ℝ)/(8*π^2):=by
  unfold Witten.RCurrent.freeCJ;field_simp [pi_ne_zero];ring
theorem physical_R_running {gs α L G10 G r:ℝ}(hg:0<gs)(ha:0<α)(hl:0<L)(ht:0<G10)
    (hG:0<G)(hr:0<r)(N:ℕ)
    (flux:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(red:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G)
    (ρ t₀ t:ℝ):HasDerivAt (rhoFlow ρ (KK.RVector.inverseCoupling L G) t₀) (-(N:ℝ)^2/(8*π^2)) t:=by
  rw [(KK.RVector.physical_source hg ha hl ht hG hr N flux iib red).1]
  convert actual_rho_beta ρ ((N:ℝ)^2/(8*π^2)) t₀ t using 1 <;>ring
#print axioms physical_R_running
#print axioms actual_mixed_boundary
#print axioms inducedAction_limit
#print axioms actual_scheme_independent
#print axioms actual_beta
#print axioms actual_Landau_pole
#print axioms selected_charge_anomaly_free
end AdS5CFT4.Protected.BoundaryPhoton
