import AdS5CFT4.Gauge.MassThermalEulerEquation
import AdS5CFT4.Gauge.MassThermalRadial
/-! The genuine Euler Gauss profile solves the original black-brane
scalar equation, normalized to one at the regular horizon. This includes
both PW scalar masses: Δ=3 (a=1/4) and BF Δ=2 (a=1/2). The finite
non-BF source is determined by dominated endpoint convergence, not by
a formal hypergeometric connection formula. -/
noncomputable section
namespace AdS5CFT4.Gauge.MassThermal
open Real Set Filter
open scoped Topology

theorem actual_gauss_ode {a t:ℝ}(ha:0<a)(ha1:a<1)(ht:t<1):
    eulerOp a t (gauss a t) (gaussPrime a t) (gaussSecond a t)=0:=by
  have J:=actual_euler_equation ha ha1 ht
  unfold eulerOp gauss gaussPrime gaussSecond
  field_simp [(normBeta_pos ha ha1).ne']
  linear_combination a*J

def profile(a x:ℝ):ℝ:=x^a*gauss a (1-x)
def profilePrime(a x:ℝ):ℝ:=a*x^(a-1)*gauss a (1-x)-x^a*gaussPrime a (1-x)
def profileSecond(a x:ℝ):ℝ:=
  a*(a-1)*x^(a-2)*gauss a (1-x)-2*a*x^(a-1)*gaussPrime a (1-x)+x^a*gaussSecond a (1-x)

theorem profile_jet {a x:ℝ}(ha:0<a)(ha1:a<1)(hx:0<x):
    HasDerivAt (profile a) (profilePrime a x) x:=by
  have h:=gauss_jet ha ha1 (show 1-x<1 by linarith)
  unfold profile profilePrime
  apply ((hasDerivAt_rpow_const (p:=a) (Or.inl hx.ne')).mul
    (h.comp x ((hasDerivAt_id' x).const_sub 1))).congr_deriv
  simp only [Function.comp_apply]
  ring
theorem profile_second_jet {a x:ℝ}(ha:0<a)(ha1:a<1)(hx:0<x):
    HasDerivAt (profilePrime a) (profileSecond a x) x:=by
  have h:=gauss_jet ha ha1 (show 1-x<1 by linarith)
  have j:=gauss_prime_jet ha ha1 (show 1-x<1 by linarith)
  unfold profilePrime profileSecond
  apply (((hasDerivAt_rpow_const (p:=a-1) (Or.inl hx.ne')).const_mul a).mul
    (h.comp x ((hasDerivAt_id' x).const_sub 1))).sub
    ((hasDerivAt_rpow_const (p:=a) (Or.inl hx.ne')).mul
      (j.comp x ((hasDerivAt_id' x).const_sub 1))) |>.congr_deriv
  rw [show a-1-1=a-2 by ring]
  simp only [Function.comp_apply]
  ring
theorem exact_regular_horizon {a:ℝ}(ha:0<a)(ha1:a<1):
    profile a 1=1:=by
  unfold profile
  rw [sub_self,one_rpow,true_regular_H ha ha1,mul_one]
theorem actual_profile_eom {a x:ℝ}(ha:0<a)(ha1:a<1)(hx:0<x):
    compactWave a x (profile a x) (profilePrime a x) (profileSecond a x)=0:=by
  unfold profile profilePrime profileSecond
  rw [actual_factored_KG hx,actual_gauss_ode ha ha1 (show 1-x<1 by linarith),mul_zero]
theorem actual_black_ODE {L H r a:ℝ}(hl:0<L)(hh:0<H)(hr:H<r)(ha:0<a)(ha1:a<1):
    deriv (radialFlux L H (profilePrime a)) r-
      AdS5CFT4.Gauge.HotShear.area L r*(16*a*(a-1)/L^2)*profile a (X H r)=0:=by
  have Xp:0<X H r:=pow_pos (div_pos hh (hh.trans hr)) _
  exact (actual_mass_KG hl hh hr a (profile a) (profilePrime a) (profileSecond a (X H r))
    (profile_jet ha ha1 Xp) (profile_second_jet ha ha1 Xp)).mpr (actual_profile_eom ha ha1 Xp)

theorem actual_UV_source {a:ℝ}(ha:0<a)(ha2:a<1/2):
    Tendsto (fun x=>profile a x/x^a) (𝓝[>] (0:ℝ))
      (𝓝 (Gamma (1-2*a)/Gamma (1-a)^2)):=by
  have Js:Tendsto (fun x:ℝ=>1-x) (𝓝[>] (0:ℝ)) (𝓝[<] (1:ℝ)):=by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have C:ContinuousAt (fun x:ℝ=>1-x) 0:=continuousAt_const.sub continuousAt_id
      simpa using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with x hx
      change 1-x<1
      have hp:0<x:=hx
      linarith
  have J:=(true_source_UV ha ha2).comp Js
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with x hx
  change gauss a (1-x)=profile a x/x^a
  unfold profile
  field_simp [(rpow_pos_of_pos (show 0<x from hx) _).ne']

def fermionHorizonPerSource:ℝ:=(Gamma (3/4))^2/sqrt π
theorem physical_delta3_mass(L:ℝ)(hL:0<L):
    (16*(1/4:ℝ)*(1/4-1)/L^2)*L^2= -3:=by field_simp [hL.ne'];norm_num
theorem physical_delta3_horizon_source:
    Tendsto (fun x=>fermionHorizonPerSource*profile (1/4) x/x^(1/4:ℝ))
      (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have L:=(actual_UV_source (by norm_num:0<(1/4:ℝ)) (by norm_num)).const_mul fermionHorizonPerSource
  have E:fermionHorizonPerSource*(Gamma (1-2*(1/4:ℝ))/Gamma (1-1/4)^2)=1:=by
    unfold fermionHorizonPerSource
    norm_num [show 1-2*(1/4:ℝ)=1/2 by norm_num,show 1-(1/4:ℝ)=3/4 by norm_num,Gamma_one_half_eq]
    field_simp [(Gamma_pos_of_pos (by norm_num:0<(3/4:ℝ))).ne',(sqrt_pos.2 pi_pos).ne']
  rw [E] at L
  convert L using 1
  funext x;ring
#print axioms actual_black_ODE
#print axioms exact_regular_horizon
#print axioms actual_UV_source
#print axioms physical_delta3_horizon_source
end AdS5CFT4.Gauge.MassThermal
