import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
/-! A genuine compact logarithmic trial in the extremal AdS₂
throat. The BF constant comes from the -1/2 logarithmic normal
weight, not an assumed indicial instability. The polynomial test
p=s²(1−s)² and its derivative vanish at both ends, making the
extended exterior test admissible. Exact integrals give a negative
direction whenever β<0 for sufficiently long logarithmic support. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNScalar
open Real MeasureTheory Set
open scoped Interval
def bump(s:ℝ):ℝ:=s^2*(1-s)^2
def bumpD(s:ℝ):ℝ:=2*s*(1-s)^2-2*s^2*(1-s)
theorem bump_jet(s:ℝ):HasDerivAt bump (bumpD s) s:=by
  unfold bump bumpD
  apply (((hasDerivAt_pow 2 s).fun_mul (((hasDerivAt_id' s).const_sub 1).fun_pow 2))).congr_deriv
  ring
theorem bump_ends:bump 0=0 ∧ bump 1=0 ∧ bumpD 0=0 ∧ bumpD 1=0:=by norm_num [bump,bumpD]
theorem bump_nonzero:bump (1/2)=1/16:=by norm_num [bump]
theorem bump_cont:Continuous bump:=by unfold bump;fun_prop
theorem bumpD_cont:Continuous bumpD:=by unfold bumpD;fun_prop
def massPrimitive(s:ℝ):ℝ:=s^5/5-2*s^6/3+6*s^7/7-s^8/2+s^9/9
def gradPrimitive(s:ℝ):ℝ:=4*s^3/3-6*s^4+52*s^5/5-8*s^6+16*s^7/7
theorem mass_primitive_jet(s:ℝ):HasDerivAt massPrimitive ((bump s)^2) s:=by
  unfold massPrimitive
  have D1:HasDerivAt (fun t:ℝ=>t^5/5) (s^4) s:=by
    apply ((hasDerivAt_pow 5 s).div_const 5).congr_deriv;ring
  have D2:=(((hasDerivAt_pow 6 s).const_mul 2).div_const 3)
  have D3:=(((hasDerivAt_pow 7 s).const_mul 6).div_const 7)
  have D4:=((hasDerivAt_pow 8 s).div_const 2)
  have D5:=((hasDerivAt_pow 9 s).div_const 9)
  apply ((((D1.fun_sub D2).fun_add D3).fun_sub D4).fun_add D5).congr_deriv
  unfold bump
  ring
theorem grad_primitive_jet(s:ℝ):HasDerivAt gradPrimitive ((bumpD s)^2) s:=by
  unfold gradPrimitive
  have D1:=(((hasDerivAt_pow 3 s).const_mul 4).div_const 3)
  have D2:=((hasDerivAt_pow 4 s).const_mul 6)
  have D3:=(((hasDerivAt_pow 5 s).const_mul 52).div_const 5)
  have D4:=((hasDerivAt_pow 6 s).const_mul 8)
  have D5:=(((hasDerivAt_pow 7 s).const_mul 16).div_const 7)
  apply ((((D1.fun_sub D2).fun_add D3).fun_sub D4).fun_add D5).congr_deriv
  unfold bumpD
  ring
theorem mass_integral:(∫s in (0:ℝ)..1,(bump s)^2)=1/630:=by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>mass_primitive_jet s) ((bump_cont.pow 2).intervalIntegrable _ _)]
  norm_num [massPrimitive]
theorem grad_integral:(∫s in (0:ℝ)..1,(bumpD s)^2)=2/105:=by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>grad_primitive_jet s) ((bumpD_cont.pow 2).intervalIntegrable _ _)]
  norm_num [gradPrimitive]
theorem cross_integral:(∫s in (0:ℝ)..1,bump s*bumpD s)=0:=by
  have D(s:ℝ):HasDerivAt (fun s=>(bump s)^2/2) (bump s*bumpD s) s:=by
    apply (((bump_jet s).pow 2).div_const 2).congr_deriv
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>D s) ((bump_cont.mul bumpD_cont).intervalIntegrable _ _)]
  norm_num [bump]
def logEnergyDensity (β T s:ℝ):ℝ:=T*((bumpD s/T-bump s/2)^2+(β-1/4)*(bump s)^2)
theorem actual_log_energy {β T:ℝ} (Tp:0<T):
    (∫s in (0:ℝ)..1,logEnergyDensity β T s)=(2/105)/T+β*T/630:=by
  let G:=fun s:ℝ=>(bumpD s)^2/T
  let M:=fun s:ℝ=>β*T*(bump s)^2
  let C:=fun s:ℝ=>bump s*bumpD s
  have E:∀s:ℝ,logEnergyDensity β T s=G s-C s+M s:=by
    intro s;unfold logEnergyDensity G C M;field_simp [Tp.ne'] <;>ring
  have GI:IntervalIntegrable G volume 0 1:=(bumpD_cont.pow 2).intervalIntegrable _ _ |>.div_const T
  have MI:IntervalIntegrable M volume 0 1:=((bump_cont.pow 2).const_mul (β*T)).intervalIntegrable _ _
  have CI:IntervalIntegrable C volume 0 1:=(bump_cont.mul bumpD_cont).intervalIntegrable _ _
  simp_rw [E]
  rw [intervalIntegral.integral_add (GI.sub CI) MI,intervalIntegral.integral_sub GI CI]
  unfold G C M
  rw [intervalIntegral.integral_div,intervalIntegral.integral_const_mul,mass_integral,grad_integral,cross_integral]
  ring
theorem BF_violating_negative {β T:ℝ} (Tp:0<T) (h:β*T^2< -12):
    (∫s in (0:ℝ)..1,logEnergyDensity β T s)<0:=by
  rw [actual_log_energy Tp]
  have E:(2/105)/T+β*T/630=(12+β*T^2)/(630*T):=by field_simp [Tp.ne'] <;>ring
  rw [E]
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)
theorem real20prime_negative:
    (∫s in (0:ℝ)..1,logEnergyDensity (-11/36) 7 s)<0:=BF_violating_negative (by norm_num) (by norm_num)
#print axioms actual_log_energy
#print axioms BF_violating_negative
#print axioms real20prime_negative
end AdS5CFT4.Gauge.RNScalar

