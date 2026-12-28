import AdS5CFT4.Gauge.KaigorodovLimit
/-! The fixed null momentum limit has vanishing entropy *current*
density even after the large boost. Using the independently measured
black horizon entropy and regular Hawking temperature, the factor
e^b is outweighed by H³∼e^{−3b/2}. This statement concerns homogeneous
thermodynamic densities, not a claim about global event horizons. -/
noncomputable section
namespace AdS5CFT4.Gauge.Kaigorodov
open Real Filter Set AdS5CFT4.Moduli
open scoped Topology

def hCoeff(μ:ℝ):ℝ:=sqrt (sqrt (2*μ))

theorem actual_horizon_scale {μ:ℝ}(mp:0<μ)(L b:ℝ):
    h L μ b=L^2*hCoeff μ*exp (-b/2):=by
  have S:sqrt (exp (-2*b))=exp (-b):=by
    rw [←show exp (-b)^2=exp (-2*b) by rw [pow_two,←exp_add];congr 1;ring]
    exact sqrt_sq (exp_pos _).le
  have T:sqrt (exp (-b))=exp (-b/2):=by
    rw [←show exp (-b/2)^2=exp (-b) by rw [pow_two,←exp_add];congr 1;ring]
    exact sqrt_sq (exp_pos _).le
  unfold h boostScale hCoeff
  rw [sqrt_mul (by positivity:0≤2*μ),S,sqrt_mul (sqrt_nonneg _),T]
  ring

def entropyMinus(L μ G b:ℝ):ℝ:=Black.horizonEntropy L (h L μ b) G*exp b/sqrt 2

theorem entropy_current_exact {L μ G:ℝ}(lp:0<L)(mp:0<μ)(b:ℝ):
    entropyMinus L μ G b=L^3*(hCoeff μ)^3/(4*G*sqrt 2)*exp (-b/2):=by
  unfold entropyMinus
  rw [Black.horizon_entropy_exact lp (h_positive lp mp b),actual_horizon_scale mp]
  have E:exp (-b/2)^3*exp b=exp (-b/2):=by
    rw [pow_succ,pow_two,←exp_add,←exp_add,←exp_add]
    congr 1;ring
  rw [show L^2*hCoeff μ*exp (-b/2)/L=L*hCoeff μ*exp (-b/2) by field_simp [lp.ne'] <;>ring]
  calc
    _=L^3*(hCoeff μ)^3/(4*G*sqrt 2)*(exp (-b/2)^3*exp b):=by ring
    _=_:=by rw [E]

theorem horizon_scale_zero:
    Tendsto (fun b:ℝ=>exp (-b/2)) atTop (𝓝 0):=by
  have T:Tendsto (fun b:ℝ=> -b/2) atTop atBot:=by
    apply tendsto_atBot.mpr;intro a
    filter_upwards [eventually_ge_atTop (-2*a)] with b hb
    linarith
  exact tendsto_exp_atBot.comp T

theorem real_entropy_density_zero {L μ G:ℝ}(lp:0<L)(mp:0<μ):
    Tendsto (entropyMinus L μ G) atTop (𝓝 0):=by
  have E:=horizon_scale_zero.const_mul (L^3*(hCoeff μ)^3/(4*G*sqrt 2))
  have T:Tendsto (fun b=>L^3*(hCoeff μ)^3/(4*G*sqrt 2)*exp (-b/2)) atTop (𝓝 0):=by simpa using E
  exact T.congr' (Eventually.of_forall fun b=>(entropy_current_exact lp mp b).symm)

theorem physical_temperature_zero {L μ:ℝ}(lp:0<L)(mp:0<μ):
    Tendsto (fun b=>Black.hawkingT L (h L μ b)) atTop (𝓝 0):=by
  have E:=horizon_scale_zero.const_mul (hCoeff μ/π)
  have T:Tendsto (fun b=>hCoeff μ/π*exp (-b/2)) atTop (𝓝 0):=by simpa using E
  apply T.congr'
  filter_upwards with b
  unfold Black.hawkingT
  rw [actual_horizon_scale mp]
  field_simp [lp.ne',pi_ne_zero] <;>ring

#print axioms entropy_current_exact
#print axioms real_entropy_density_zero
#print axioms physical_temperature_zero
end AdS5CFT4.Gauge.Kaigorodov
