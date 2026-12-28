import AdS5CFT4.Gauge.CCLPFixedBranchData
import AdS5CFT4.Gauge.CCLPFixedArea
/-! Actual leading fixed Q,J thermal response; derivatives of spin
and charge parameters vanish at the BPS root, not imposed by choosing
a fixed-spin path. The physical entropy and temperature previously
bound to original equal-spin metric and surface gravity. -/
noncomputable section
namespace AdS5CFT4.Gauge.CCLPFixed
open Real Filter
open scoped Topology

def sSlope(G a:ℝ):ℝ:=π^2*a*(3-a)/(2*G*(1-a)^2*(1+a)*sqrt (x0 a))
def tSlope(a:ℝ):ℝ:=(5*a+1)/(2*π*a*(1+a)*sqrt (x0 a))
def heatSlope(G a:ℝ):ℝ:=π^3*a^2*(3-a)/(G*(1-a)^2*(5*a+1))

theorem base_x_pos {a:ℝ}(ap:0<a):0<x0 a:=by unfold x0;positivity
theorem base_areaN(a:ℝ):areaN a (q0 a) (x0 a)=2*a*(1+a)^2*x0 a:=by
  simp only [areaN,R,q0,x0];ring
theorem base_tempN(a:ℝ):tempN a (q0 a) (x0 a)=0:=by
  simp only [tempN,q0,x0];ring
theorem base_temp(a:ℝ):temperature a (q0 a) (x0 a)=0:=by simp [temperature,base_tempN]

theorem along_xi_area_jet {a:ℝ}(ap:0<a)(au:a<1){b:ℝ→ℝ}
    (b0:b (x0 a)=a)(bd:HasDerivAt b 0 (x0 a)):
    HasDerivAt (fun x=>X (b x)) 0 (x0 a) ∧
    HasDerivAt (fun x=>areaN (b x) (q a (b x)) x) (4*a*(1+a)) (x0 a):=by
  have Q:= (along_parameters ap au b0 bd).1
  have J:=hasDerivAt_id' (x0 a)
  have Rj:=J.add (bd.fun_pow 2)
  constructor
  · apply ((bd.fun_pow 2).const_sub 1).congr_deriv
    ring
  · apply ((Rj.fun_pow 2).add ((bd.fun_pow 2).mul Q)).congr_deriv
    simp only [Pi.add_apply,b0]
    unfold x0
    ring

theorem actual_entropy_jet {a G:ℝ}(ap:0<a)(au:a<1)(Gp:0<G){b:ℝ→ℝ}
    (b0:b (x0 a)=a)(bd:HasDerivAt b 0 (x0 a)):
    HasDerivAt (fun x=>entropy G (b x) (q a (b x)) x) (sSlope G a) (x0 a):=by
  have xp:=base_x_pos ap
  have Xp:=Xpos ap au
  have Q: q a (b (x0 a))=q0 a:=(along_parameters ap au b0 bd).2.2.1
  obtain ⟨Xj,Nj⟩:=along_xi_area_jet ap au b0 bd
  have Rj:=hasDerivAt_sqrt xp.ne'
  have A:=Nj.const_mul (π^2)
  have B:=((Xj.fun_pow 2).const_mul (2*G)).mul Rj
  have Bn:(2*G*(X (b (x0 a)))^2)*sqrt (x0 a)≠0:=by rw [b0];positivity
  apply (A.div B Bn).congr_deriv
  simp only [Pi.mul_apply,b0,(fixed_base ap au).1,base_areaN]
  unfold sSlope
  field_simp [Gp.ne',Xp.ne',xp.ne',sqrt_ne_zero'.2 xp,show 1-a≠0 by linarith,show 1+a≠0 by positivity]
  rw [sq_sqrt xp.le]
  unfold X x0
  ring

theorem along_tempN_jet {a:ℝ}(ap:0<a)(au:a<1){b:ℝ→ℝ}
    (b0:b (x0 a)=a)(bd:HasDerivAt b 0 (x0 a)):
    HasDerivAt (fun x=>tempN (b x) (q a (b x)) x) (2*x0 a*(1+a)*(5*a+1)) (x0 a):=by
  have Q:= (along_parameters ap au b0 bd).1
  have J:=hasDerivAt_id' (x0 a)
  have Z:=(((J.const_mul 2).const_add 1).add ((bd.fun_pow 2).const_mul 2))
  have E:=((J.fun_pow 2).mul Z).sub (((bd.fun_pow 2).add Q).fun_pow 2)
  apply E.congr_deriv
  simp only [Pi.add_apply,b0]
  unfold x0
  ring

theorem actual_temperature_jet {a:ℝ}(ap:0<a)(au:a<1){b:ℝ→ℝ}
    (b0:b (x0 a)=a)(bd:HasDerivAt b 0 (x0 a)):
    HasDerivAt (fun x=>temperature (b x) (q a (b x)) x) (tSlope a) (x0 a):=by
  have xp:=base_x_pos ap
  have B:=along_tempN_jet ap au b0 bd
  have Q: q a (b (x0 a))=q0 a:=(along_parameters ap au b0 bd).2.2.1
  have N:= (along_xi_area_jet ap au b0 bd).2
  have Rj:=hasDerivAt_sqrt xp.ne'
  have D:= (Rj.const_mul (2*π)).mul N
  have Dn:2*π*sqrt (x0 a)*areaN (b (x0 a)) (q a (b (x0 a))) (x0 a)≠0:=by
    rw [b0,(fixed_base ap au).1,base_areaN];positivity
  apply (B.div D Dn).congr_deriv
  simp only [Pi.mul_apply,b0,(fixed_base ap au).1,base_areaN,base_tempN,zero_mul,sub_zero]
  unfold tSlope
  field_simp [pi_ne_zero,ap.ne',xp.ne',sqrt_ne_zero'.2 xp,show 1+a≠0 by positivity]

theorem positive_thermal_slope {a:ℝ}(ap:0<a):0<tSlope a:=by
  have xp:=base_x_pos ap
  unfold tSlope
  positivity

theorem exact_slope_ratio {a G:ℝ}(ap:0<a)(au:a<1)(Gp:0<G):sSlope G a/tSlope a=heatSlope G a:=by
  have xp:=base_x_pos ap
  unfold sSlope tSlope heatSlope
  field_simp [Gp.ne',ap.ne',pi_ne_zero,sqrt_ne_zero'.2 xp,show 1-a≠0 by linarith,show 1+a≠0 by positivity,show 5*a+1≠0 by positivity]

theorem true_fixed_heat_slope {a G:ℝ}(ap:0<a)(au:a<1)(Gp:0<G){b:ℝ→ℝ}
    (b0:b (x0 a)=a)(bd:HasDerivAt b 0 (x0 a)):
    Tendsto (fun x=>(entropy G (b x) (q a (b x)) x-entropy G a (q0 a) (x0 a))/
      temperature (b x) (q a (b x)) x) (𝓝[>] (x0 a)) (𝓝 (heatSlope G a)):=by
  have Q: q a (b (x0 a))=q0 a:=(along_parameters ap au b0 bd).2.2.1
  have S:=actual_entropy_jet ap au Gp b0 bd
  have T:=actual_temperature_jet ap au b0 bd
  have SS:=S.tendsto_slope.mono_left (nhdsWithin_mono _ (show Set.Ioi (x0 a)⊆({x0 a}:Set ℝ)ᶜ from fun x hx=>ne_of_gt hx))
  have TT:=T.tendsto_slope.mono_left (nhdsWithin_mono _ (show Set.Ioi (x0 a)⊆({x0 a}:Set ℝ)ᶜ from fun x hx=>ne_of_gt hx))
  have P:=positive_thermal_slope ap
  have E:=SS.div TT P.ne'
  rw [exact_slope_ratio ap au Gp] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  change x0 a<x at hx
  simp only [Pi.div_apply,slope_def_field,b0,(fixed_base ap au).1,base_temp,sub_zero]
  field_simp [show x-x0 a≠0 by linarith]

#print axioms actual_entropy_jet
#print axioms actual_temperature_jet
#print axioms true_fixed_heat_slope
end AdS5CFT4.Gauge.CCLPFixed
