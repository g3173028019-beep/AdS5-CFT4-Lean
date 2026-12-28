import AdS5CFT4.Gauge.JPLeadingProfile
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! Actual local dilation of the original leading Bjorken FG ansatz.
At reference proper time τ0>0, let λ=τ0^(s/4), ε=λ/τ0,
τ=τ0+λt, y=εy_new, x_perp=λx_new,
z=λ(x/Δ)^(1/4). Then x_eff=x(1+εt)^(-s).
The formula below is the literal diagonal pullback, with radial
coordinate x; joint C² regularity across ε=0 proves convergence of
metric and derivative jets on each fixed exterior point. -/
noncomputable section
namespace AdS5CFT4.Gauge.JP
open Real Filter Set
open scoped Topology
abbrev C:=ℝ×ℝ×ℝ
def u(p:C):ℝ:=1+p.1*p.2.1
def xeff(s:ℝ)(p:C):ℝ:=p.2.2*exp (-s*log (u p))
def v(s x:ℝ):ℝ:=exp (log (x/delta s)/4)
def moveFactor(s:ℝ)(p:C)(i:Fin 4):ℝ:=
    exp (profile s (xeff s p) i-log (p.2.2/delta s)/2)*(if i=1 then u p^2 else 1)
def lambda(s τ:ℝ):ℝ:=exp (s/4*log τ)
def slow(s τ:ℝ):ℝ:=lambda s τ/τ
theorem true_v_jet{s x:ℝ}(xp:0<x):HasDerivAt (v s) (v s x/(4*x)) x:=by
  unfold v
  apply ((((hasDerivAt_id' x).div_const (delta s)).log (div_pos xp (delta_pos s)).ne').div_const 4).exp.congr_deriv
  field_simp [xp.ne',(delta_pos s).ne']
  <;>ring
theorem true_v_pow {s x:ℝ}(xp:0<x):delta s*(v s x)^4=x:=by
  unfold v
  rw [←exp_nat_mul]
  norm_num
  rw [show 4*(log (x/delta s)/4)=log (x/delta s) by ring,exp_log (div_pos xp (delta_pos s))]
  field_simp [(delta_pos s).ne']
theorem true_scaled_argument {s τ t x:ℝ}(tp:0<τ)(xp:0<x)(up:0<u (slow s τ,t,x)):
    delta s*((lambda s τ*v s x)/lambda s (τ+lambda s τ*t))^4=xeff s (slow s τ,t,x):=by
  have U:τ+lambda s τ*t=τ*u (slow s τ,t,x):=by unfold u slow;norm_num;field_simp [tp.ne']
  have L:lambda s (τ+lambda s τ*t)=lambda s τ*exp (s/4*log (u (slow s τ,t,x))):=by
    rw [U]
    unfold lambda
    rw [log_mul tp.ne' up.ne',mul_add,exp_add]
  rw [L,show lambda s τ*v s x/(lambda s τ*exp (s/4*log (u (slow s τ,t,x))))=v s x/exp (s/4*log (u (slow s τ,t,x))) by field_simp [(exp_pos (s/4*log (u (slow s τ,t,x)))).ne',show lambda s τ≠0 from (exp_pos _).ne'],div_pow]
  calc
    _=x/(exp (s/4*log (u (slow s τ,t,x))))^4:=by rw [←mul_div_assoc,true_v_pow xp]
    _=_:=by
      unfold xeff
      rw [←exp_nat_mul,show ((4:ℕ):ℝ)*(s/4*log (u (slow s τ,t,x)))=s*log (u (slow s τ,t,x)) by norm_num;ring]
      rw [show -s*log (u (slow s τ,t,x))= -(s*log (u (slow s τ,t,x))) by ring,exp_neg]
      rfl
theorem moving_at_zero(s t x:ℝ)(i:Fin 4):moveFactor s (0,t,x) i=frameScale s x i^2:=by
  unfold moveFactor xeff u frameScale
  simp
  rw [←exp_nat_mul]
  norm_num
  congr 1
  ring
theorem moving_C2 {s t x:ℝ}(xp:0<x)(x1:x<1)(i:Fin 4):
    ContDiffAt ℝ 2 (fun p=>moveFactor s p i) (0,t,x):=by
  have U:ContDiffAt ℝ 2 u (0,t,x):=by unfold u;fun_prop
  have U0:u (0,t,x)=1:=by simp [u]
  have X:ContDiffAt ℝ 2 (xeff s) (0,t,x):=by
    unfold xeff
    fun_prop (disch:=rw [U0];norm_num)
  have X0:xeff s (0,t,x)=x:=by simp [xeff,u]
  have P:ContDiffAt ℝ 2 (fun p=>profile s (xeff s p) i) (0,t,x):=by
    unfold profile A m
    fun_prop (disch:=first | (rw [X0];linarith) | positivity [delta_pos s])
  have Y:ContDiffAt ℝ 2 (fun p:C=>log (p.2.2/delta s)/2) (0,t,x):=by
    fun_prop (disch:=change x/delta s≠0;positivity [delta_pos s])
  unfold moveFactor
  apply (P.sub Y).exp.mul
  split_ifs <;>first | exact U.pow 2 | exact contDiffAt_const
theorem actual_metric_jet_convergence {s t x:ℝ}(xp:0<x)(x1:x<1)(i:Fin 4):
    ContinuousAt (moveFactor s · i) (0,t,x)∧
    ContinuousAt (fderiv ℝ (moveFactor s · i)) (0,t,x)∧
    ContinuousAt (fderiv ℝ (fderiv ℝ (moveFactor s · i))) (0,t,x):=by
  have H:=moving_C2 (s:=s) (t:=t) xp x1 i
  exact ⟨H.continuousAt,H.continuousAt_fderiv (by decide),
    (H.fderiv_right (m:=1) (by decide)).continuousAt_fderiv (by decide)⟩
theorem slow_tends_zero {s:ℝ}(s4:s<4):Tendsto (slow s) atTop (𝓝 0):=by
  have H:=tendsto_rpow_neg_atTop (show 0<1-s/4 by linarith)
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with τ ht
  unfold slow lambda
  rw [rpow_def_of_pos ht,show log τ*(-(1-s/4))=(s/4*log τ)-log τ by ring,exp_sub,exp_log ht]
#print axioms true_scaled_argument
#print axioms actual_metric_jet_convergence
#print axioms slow_tends_zero
end AdS5CFT4.Gauge.JP
