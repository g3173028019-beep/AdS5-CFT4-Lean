import AdS5CFT4.Gauge.RNOffshellLimit
import AdS5CFT4.Gauge.RNOffshellSmooth
/-! True negative smooth bolt direction of the actual fixed-charge
Euclidean action. Temperature slope and energy/entropy derivatives
are evaluated explicitly on the same off-shell family.
This is a restricted Hessian direction, not an eigenvalue proof
of the complete gauge-fixed transverse-traceless Euclidean operator. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNOffshell
open Real Filter Set
open scoped Topology
open AdS5CFT4.Moduli.Global.RN (mass qSq)
def temp(L h a:ℝ):ℝ:=κ L h a/(2*Real.pi)
def tempSlope(L h a:ℝ):ℝ:=(-1/h^2+2/L^2+5*qSq a/h^6)/(2*Real.pi)
def entropyD(G h:ℝ):ℝ:=3*Real.pi^2*h^2/(2*G)
theorem actual_energy_jet{L G h:ℝ}(lp:0<L)(gp:0<G)(hp:0<h)(a:ℝ):
    HasDerivAt (fun h=>energy L G h a) (entropyD G h*temp L h a) h:=by
  unfold energy mass
  have A:=((hasDerivAt_id' h).pow 2).add (((hasDerivAt_id' h).pow 4).div_const (L^2))
  have B:=(hasDerivAt_const h (a^2)).div (((hasDerivAt_id' h).pow 2).const_mul 3) (show (fun t:ℝ=>3*t^2) h≠0 by positivity)
  apply ((((A.add B).const_mul (3*Real.pi)).div_const (8*G))).congr_deriv
  unfold entropyD temp κ d0 qSq
  simp
  field_simp [lp.ne',gp.ne',hp.ne',Real.pi_ne_zero];ring
theorem actual_entropy_jet(G h:ℝ):
    HasDerivAt (entropy G) (entropyD G h) h:=by
  unfold entropy entropyD
  apply (((hasDerivAt_id' h).pow 3).const_mul (Real.pi^2) |>.div_const (2*G)).congr_deriv
  norm_num;ring
theorem actual_temp_jet{L h:ℝ}(lp:0<L)(hp:0<h)(a:ℝ):
    HasDerivAt (fun h=>temp L h a) (tempSlope L h a) h:=by
  have E:(fun s=>temp L s a)=ᶠ[𝓝 h](fun s=>(1/s+2*s/L^2-qSq a/s^5)/(2*Real.pi)):=by
    filter_upwards [eventually_gt_nhds hp] with s hs
    unfold temp κ d0
    field_simp [hs.ne',lp.ne',pi_ne_zero] <;>ring
  have J:HasDerivAt (fun s=>(1/s+2*s/L^2-qSq a/s^5)/(2*Real.pi)) (tempSlope L h a) h:=by
    have A:=(hasDerivAt_const h (1:ℝ)).div (hasDerivAt_id' h) hp.ne'
    have B:=((hasDerivAt_id' h).const_mul 2).div_const (L^2)
    have C:=(hasDerivAt_const h (qSq a)).div ((hasDerivAt_id' h).pow 5) (pow_ne_zero _ hp.ne')
    apply (((A.add B).sub C).div_const (2*Real.pi)).congr_deriv
    unfold tempSlope
    simp;field_simp [hp.ne',lp.ne',pi_ne_zero];ring
  exact J.congr_of_eventuallyEq E
theorem actual_fixed_action_jet{L G h:ℝ}(lp:0<L)(gp:0<G)(hp:0<h)(β a:ℝ):
    HasDerivAt (fun h=>fixedAction L G β h a) (entropyD G h*(β*temp L h a-1)) h:=by
  unfold fixedAction
  apply (((actual_energy_jet lp gp hp a).const_mul β).sub (actual_entropy_jet G h)).congr_deriv
  ring
theorem actual_stationary{L G h a:ℝ}(lp:0<L)(gp:0<G)(hp:0<h)(T:0<d0 L h a):
    deriv (fun s=>fixedAction L G (2*Real.pi/κ L h a) s a) h=0:=by
  rw [(actual_fixed_action_jet lp gp hp _ _).deriv]
  unfold temp
  field_simp [(κ_pos hp T).ne',pi_ne_zero]
  ring
theorem actual_hessian{L G h a:ℝ}(lp:0<L)(gp:0<G)(hp:0<h)(T:0<d0 L h a):
    HasDerivAt (deriv (fun s=>fixedAction L G (2*Real.pi/κ L h a) s a))
      (entropyD G h*(2*Real.pi/κ L h a)*tempSlope L h a) h:=by
  let β:=2*Real.pi/κ L h a
  have S:HasDerivAt (entropyD G) (6*Real.pi^2*h/(2*G)) h:=by
    unfold entropyD
    apply (((hasDerivAt_id' h).pow 2).const_mul (3*Real.pi^2) |>.div_const (2*G)).congr_deriv
    norm_num;ring
  have E:(deriv (fun s=>fixedAction L G β s a))=ᶠ[𝓝 h]
      (fun s=>entropyD G s*(β*temp L s a-1)):=
    (eventually_gt_nhds hp).mono (fun s hs=>(actual_fixed_action_jet lp gp hs β a).deriv)
  have J:=S.fun_mul (((actual_temp_jet lp hp a).const_mul β).sub_const 1)
  have Z:β*temp L h a-1=0:=by dsimp [β,temp];field_simp [(κ_pos hp T).ne',pi_ne_zero];ring
  apply (J.congr_of_eventuallyEq E).congr_deriv
  rw [Z, mul_zero,zero_add]
  unfold β;ring
theorem true_negative_direction{L G h a:ℝ}(lp:0<L)(gp:0<G)(hp:0<h)(T:0<d0 L h a)
    (unstable:tempSlope L h a<0):
    deriv (deriv (fun s=>fixedAction L G (2*Real.pi/κ L h a) s a)) h<0:=by
  rw [(actual_hessian lp gp hp T).deriv]
  have S:0<entropyD G h:=by unfold entropyD;positivity
  have B:0<2*Real.pi/κ L h a:=by positivity [κ_pos hp T]
  exact mul_neg_of_pos_of_neg (mul_pos S B) unstable
theorem actual_smooth_family_near{L G h a:ℝ}(lp:0<L)(gp:0<G)(hp:0<h)(T:0<d0 L h a):
    ∀ᶠs in 𝓝 h,0<s∧0<d0 L s a∧
      Tendsto (relativeAction L G (2*Real.pi/κ L h a) s a (κ L h a)) atTop
        (𝓝 (fixedAction L G (2*Real.pi/κ L h a) s a)):=by
  have C:ContinuousAt (fun s=>d0 L s a) h:=by
    unfold d0
    have B:ContinuousAt (fun s:ℝ=>s^4) h:=by fun_prop
    have H:ContinuousAt (fun s:ℝ=>qSq a/s^4) h:=
      continuousAt_const.div B (show (fun s:ℝ=>s^4) h≠0 by positivity)
    exact ((continuousAt_const.add (((continuousAt_id.pow 2).const_mul 2).div_const (L^2))).sub H)
  filter_upwards [eventually_gt_nhds hp,C.tendsto.eventually (Ioi_mem_nhds T)] with s hs S
  exact ⟨hs,S,canonical_limit lp gp hs (κ_pos hp T) S⟩
#print axioms true_negative_direction
#print axioms actual_smooth_family_near
end AdS5CFT4.Gauge.RNOffshell
