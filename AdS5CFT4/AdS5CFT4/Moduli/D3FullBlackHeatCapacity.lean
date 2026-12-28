import AdS5CFT4.Moduli.D3FullBlackFixedCharge
/-! Actual fixed-charge temperature and Bekenstein-Hawking
entropy derivatives, not merely a relabeling of independently
given response functions. The heat capacity is interpreted
only away from the genuine temperature turning point. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3
open Real Filter
open scoped Topology
theorem fixedT_pos {L k:ℝ}(lp:0<L)(kp:0<k):0<fixedT L k:=
    actual_temperature_pos (fixedC_pos lp kp) (fixedh_pos lp kp)
theorem fixedArea_pos {L k:ℝ}(lp:0<L)(kp:0<k):0<fixedArea L k:=
    actual_area_pos (fixedC_pos lp kp) (fixedh_pos lp kp)
theorem fixedT_diff {L k:ℝ}(lp:0<L)(kp:0<k):DifferentiableAt ℝ (fixedT L) k:=by
  have H:=pow_pos (fixedT_pos lp kp) 4
  have s:=((actual_Tpow_jet lp kp).sqrt H.ne').sqrt (sqrt_pos.mpr H).ne'
  have E:fixedT L=ᶠ[𝓝 k] (fun x=>sqrt (sqrt ((fixedT L x)^4))):=by
    filter_upwards [lt_mem_nhds kp] with x xp
    rw [show (fixedT L x)^4=((fixedT L x)^2)^2 by ring,
      sqrt_sq (sq_nonneg _),sqrt_sq (fixedT_pos lp xp).le]
  exact (s.congr_of_eventuallyEq E).differentiableAt
theorem fixedArea_diff {L k:ℝ}(lp:0<L)(kp:0<k):DifferentiableAt ℝ (fixedArea L) k:=by
  have p:=pow_pos (fixedArea_pos lp kp) 8
  have s:=(((actual_Apow_jet lp kp).sqrt p.ne').sqrt (sqrt_pos.mpr p).ne').sqrt
    (sqrt_pos.mpr (sqrt_pos.mpr p)).ne'
  have E:fixedArea L=ᶠ[𝓝 k] (fun x=>sqrt (sqrt (sqrt ((fixedArea L x)^8)))):=by
    filter_upwards [lt_mem_nhds kp] with x xp
    rw [show (fixedArea L x)^8=(((fixedArea L x)^2)^2)^2 by ring,
      sqrt_sq (sq_nonneg _),sqrt_sq (sq_nonneg _),sqrt_sq (fixedArea_pos lp xp).le]
  exact (s.congr_of_eventuallyEq E).differentiableAt
theorem fixedT_real_slope {L k:ℝ}(lp:0<L)(kp:0<k):
    (0<deriv (fixedT L) k↔k<2)∧(deriv (fixedT L) k=0↔k=2)∧
      (deriv (fixedT L) k<0↔2<k):=by
  have j:=((fixedT_diff lp kp).hasDerivAt.pow 4).deriv
  have je:deriv (fun x=>(fixedT L x)^4) k=4*(fixedT L k)^3*deriv (fixedT L) k:=by
    change deriv (fun x=>(fixedT L x)^4) k=_ at j
    simpa using j
  have p:0<4*(fixedT L k)^3:=by positivity [fixedT_pos lp kp]
  have z:=actual_Tpow_slope_sign lp kp
  simp only [je,mul_pos_iff_of_pos_left p,mul_eq_zero,p.ne',false_or] at z
  have neg:(4*(fixedT L k)^3*deriv (fixedT L) k<0)↔deriv (fixedT L) k<0:=by
    calc _↔4*(fixedT L k)^3*deriv (fixedT L) k<4*(fixedT L k)^3*0:=by rw [mul_zero]
      _↔_:=mul_lt_mul_iff_of_pos_left p
  rw [neg] at z
  exact z
theorem fixedArea_real_slope {L k:ℝ}(lp:0<L)(kp:0<k):
    0<deriv (fixedArea L) k:=by
  have j:=((fixedArea_diff lp kp).hasDerivAt.pow 8).deriv
  have je:deriv (fun x=>(fixedArea L x)^8) k=8*(fixedArea L k)^7*deriv (fixedArea L) k:=by
    change deriv (fun x=>(fixedArea L x)^8) k=_ at j
    simpa using j
  have p:0<8*(fixedArea L k)^7:=by positivity [fixedArea_pos lp kp]
  have z:=actual_Apow_slope_pos lp kp
  rw [je,mul_pos_iff_of_pos_left p] at z
  exact z
def entropy(G L k:ℝ):ℝ:=π^3/(4*G)*fixedArea L k
def Ccharge(G L k:ℝ):ℝ:=fixedT L k*deriv (entropy G L) k/deriv (fixedT L) k
theorem actual_entropy_jet {G L k:ℝ}(Gp:0<G)(lp:0<L)(kp:0<k):
    0<deriv (entropy G L) k:=by
  unfold entropy
  rw [((fixedArea_diff lp kp).hasDerivAt.const_mul (π^3/(4*G))).deriv]
  positivity [fixedArea_real_slope lp kp,pi_pos]
theorem actual_fixed_charge_heat_sign {G L k:ℝ}(Gp:0<G)(lp:0<L)(kp:0<k):
    (k<2→0<Ccharge G L k)∧(2<k→Ccharge G L k<0)∧
    (deriv (fixedT L) k=0↔k=2):=by
  have E:=fixedT_real_slope lp kp
  have num:=mul_pos (fixedT_pos lp kp) (actual_entropy_jet Gp lp kp)
  refine ⟨?_,?_,E.2.1⟩
  · intro h
    exact div_pos num (E.1.mpr h)
  · intro h
    exact div_neg_of_pos_of_neg num (E.2.2.mpr h)
#print axioms fixedT_real_slope
#print axioms fixedArea_real_slope
#print axioms actual_fixed_charge_heat_sign
end AdS5CFT4.Moduli.FullBlackD3
