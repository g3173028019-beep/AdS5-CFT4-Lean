import AdS5CFT4.Gauge.KaigorodovBoost
/-! Fixed-radius exterior metric and physical boundary stress in the
double-scaling limit. The actual independent black Brown–York
energy/pressure are boosted before taking b→∞. The result equals
the independently calculated normalizable pp-wave Brown–York stress,
not an assertion about an unboosted vanishing-temperature state. -/
noncomputable section
namespace AdS5CFT4.Gauge.Kaigorodov
open Real Filter Set AdS5CFT4.Moduli
open scoped Topology BigOperators

theorem scale_zero:Tendsto boostScale atTop (𝓝 0):=by
  have T:Tendsto (fun b:ℝ=> -2*b) atTop atBot:=by
    apply tendsto_atBot.mpr;intro a
    filter_upwards [eventually_ge_atTop (-a/2)] with b hb
    linarith
  exact tendsto_exp_atBot.comp T

theorem actual_exterior_eventually(μ z:ℝ):∀ᶠ b in atTop,0<f μ (boostScale b) z:=by
  have C:Continuous (fun e:ℝ=>f μ e z):=by unfold f;fun_prop
  have T:=C.continuousAt (x:=0) |>.tendsto.comp scale_zero
  have E:f μ 0 z=1:=by simp [f]
  rw [E] at T
  exact T.eventually (eventually_gt_nhds zero_lt_one)

theorem wave_quadratic(L μ:ℝ){z:ℝ}(zp:0<z)(a:X):
    boostNorm L μ 0 z a=∑i:Fin 5,∑j:Fin 5,NullWave.metric L μ z i j*a i*a j:=by
  unfold boostNorm f NullWave.metric
  simp [NullWave.eta,NullWave.delta,Fin.sum_univ_succ]
  field_simp [zp.ne'] <;>ring

theorem actual_metric_limit {L μ z:ℝ}(lp:0<L)(mp:0<μ)(zp:0<z)(a:X):
    Tendsto (fun b=>originalNorm L (h L μ b) z b a) atTop
      (𝓝 (∑i:Fin 5,∑j:Fin 5,NullWave.metric L μ z i j*a i*a j)):=by
  have C:ContinuousAt (fun e=>boostNorm L μ e z a) 0:=by unfold boostNorm f;fun_prop (disch:=norm_num)
  have T:=C.tendsto.comp scale_zero
  rw [wave_quadratic L μ zp a] at T
  apply T.congr'
  filter_upwards [actual_exterior_eventually μ z] with b ex
  exact (physical_boost_norm lp mp zp b ex a).symm

/-- Actual boundary velocity one-form boost applied to the measured
rest-frame covariant energy/pressure of the same EF black solution. -/
def boostedStress(L H G b:ℝ)(a:X):ℝ:=
    Black.energy L H G*(dt b a)^2+Black.pressure L H G*((dx b a)^2+(a 3)^2+(a 4)^2)

def finiteBoostStress(L μ G e:ℝ)(a:X):ℝ:=
    L^3*μ/(8*π*G)*(e*(-2*a 1*a 2+(a 3)^2+(a 4)^2)+2*(a 1+e*a 2)^2)

theorem exact_boosted_boundary {L μ G:ℝ}(lp:0<L)(mp:0<μ)(gp:0<G)(b:ℝ)(a:X):
    boostedStress L (h L μ b) G b a=finiteBoostStress L μ G (boostScale b) a:=by
  unfold boostedStress Black.energy Black.pressure
  rw [measured_mass mp]
  have Q:=lorentz_norm b a
  have E:exp (-b)*exp b=1:=by rw [←exp_add,neg_add_cancel,exp_zero]
  have U:boostScale b=(exp (-b))^2:=by unfold boostScale;rw [pow_two,←exp_add];congr 1;ring
  have W:boostScale b*(dt b a)^2=(a 1+boostScale b*a 2)^2/2:=by
    unfold dt;rw [U]
    field_simp [show sqrt (2:ℝ)≠0 by positivity]
    rw [show (sqrt (2:ℝ))^2=2 by norm_num]
    have X:exp (-b)*(exp b*a 1+exp (-b)*a 2)=a 1+(exp (-b))^2*a 2:=by
      linear_combination a 1*E
    linear_combination 2*(exp (-b)*(exp b*a 1+exp (-b)*a 2)+a 1+(exp (-b))^2*a 2)*X
  have P:2*μ*boostScale b*L^8/(16*π*G*L^5)=L^3*μ/(8*π*G)*boostScale b:=by
    field_simp [lp.ne',gp.ne',pi_ne_zero] <;>ring
  have S:3*(2*μ*boostScale b*L^8)/(16*π*G*L^5)=3*(L^3*μ/(8*π*G)*boostScale b):=by
    rw [←P];ring
  rw [S,P]
  unfold finiteBoostStress
  linear_combination (L^3*μ/(8*π*G))*(boostScale b*Q+4*W)

theorem exact_null_stress_match {L μ G z:ℝ}(lp:0<L)(gp:0<G)(zp:0<z)(a:X):
    finiteBoostStress L μ G 0 a=
      ∑i:Fin 4,∑j:Fin 4,NullWave.stress L μ G z i j*a (NullWave.inject i)*a (NullWave.inject j):=by
  simp_rw [NullWave.actual_stress lp gp zp]
  unfold finiteBoostStress
  norm_num [Fin.sum_univ_succ,NullWave.delta,NullWave.inject]
  ring

theorem actual_boost_stress_limit {L μ G z:ℝ}(lp:0<L)(mp:0<μ)(gp:0<G)(zp:0<z)(a:X):
    Tendsto (fun b=>boostedStress L (h L μ b) G b a) atTop
      (𝓝 (∑i:Fin 4,∑j:Fin 4,NullWave.stress L μ G z i j*a (NullWave.inject i)*a (NullWave.inject j))) :=by
  have C:Continuous (fun e=>finiteBoostStress L μ G e a):=by unfold finiteBoostStress;fun_prop
  have T:=C.continuousAt (x:=0) |>.tendsto.comp scale_zero
  rw [exact_null_stress_match lp gp zp] at T
  exact T.congr' (Eventually.of_forall fun b=>(exact_boosted_boundary lp mp gp b a).symm)

#print axioms actual_metric_limit
#print axioms actual_boost_stress_limit
end AdS5CFT4.Gauge.Kaigorodov
