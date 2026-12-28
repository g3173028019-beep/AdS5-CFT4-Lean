import AdS5CFT4.Gauge.RNVaidyaDust
import AdS5CFT4.Moduli.D3ChargedThermo
/-! The charged dust stress is not separately conserved. Its actual
covariant divergence balances the genuine Maxwell external current,
including Newton and R-charge source normalization. The total
energy/charge incoming rate has a radially varying electric work term. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNVaidya
open Real AdS5CFT4.Moduli.Black AdS5CFT4.Moduli.Charge
open AdS5CFT4.Gauge.Vaidya Ix
def raisedStress(G a dm da r:ℝ)(i j:Ix):ℝ:=
    if i=Ix.r ∧ j=v then amplitude G a dm da r else 0
theorem actual_raised_stress(L G a dm da r F:ℝ)(i j:Ix):
    raise (inverse L r F) (stress G a dm da r) i j=raisedStress G a dm da r i j:=by
  cases i <;>cases j <;>simp [raise,inverse,stress,sum5,raisedStress]
def stressDiv(L G:ℝ)(m a dm da:Time)(t r:ℝ)(j:Ix):ℝ:=
  sum5 (fun i=>coordD (fun s u=>raise (gi L m a s u) (stress G (a s) (dm s) (da s) u) i j) t r i+
    sum5 (fun k=>realGamma L m a t r i i k*raise (gi L m a t r) (stress G (a t) (dm t) (da t) r) k j-
      realGamma L m a t r k i j*raise (gi L m a t r) (stress G (a t) (dm t) (da t) r) i k))
theorem force_density {L G t r:ℝ}{m a dm da:Time}
    (M:HasDerivAt m (dm t) t)(A:HasDerivAt a (da t) t)(lp:0<L)(gp:0<G)(rp:0<r)(j:Ix):
    stressDiv L G m a dm da t r j=
      if j=v then 2*a t*da t/(8*Real.pi*G*r^6) else 0:=by
  have D:deriv (fun u=>amplitude G (a t) (dm t) (da t) u) r=
      (-9*dm t/(2*r^4)+5*a t*da t/r^6)/(8*Real.pi*G):=by
    apply HasDerivAt.deriv
    unfold amplitude
    apply ((((hasDerivAt_const r (3*dm t)).div (((hasDerivAt_id' r).pow 3).const_mul 2) (show 2*r^3≠0 by positivity)).fun_sub
      ((hasDerivAt_const r (a t*da t)).div ((hasDerivAt_id' r).pow 5) (pow_ne_zero _ rp.ne'))).div_const
      (8*Real.pi*G)).congr_deriv
    simp only [Pi.pow_apply]
    field_simp [rp.ne',gp.ne',Real.pi_ne_zero];ring
  unfold stressDiv gi
  simp_rw [actual_raised_stress,true_gamma M A lp rp]
  cases j <;>simp [sum5,coordD,raisedStress,conn,coeff,D,ite_mul,mul_ite,ite_div]
  all_goals try split_ifs
  all_goals try simp_all
  all_goals unfold amplitude
  all_goals field_simp [lp.ne',gp.ne',rp.ne',Real.pi_ne_zero] <;>ring
theorem actual_lorentz_action {L G t r:ℝ}{m a dm da:Time}
    (M:HasDerivAt m (dm t) t)(A:HasDerivAt a (da t) t)(lp:0<L)(gp:0<G)(rp:0<r)(b:Time)(j:Ix):
    stressDiv L G m a dm da t r j=
      -(sum5 (fun i=>realF b a t r j i*externalJ (da t) r i))/(16*Real.pi*G):=by
  rw [force_density M A lp gp rp]
  simp_rw [true_field b a t rp]
  cases j <;>simp [sum5,electric,externalJ,fluxE]
  all_goals field_simp [gp.ne',rp.ne',Real.pi_ne_zero] <;>ring
def power(L G a dm da r:ℝ):ℝ:=(r/L)^3*raisedStress G a dm da r Ix.r v
def injectedEnergy(L G dm:ℝ):ℝ:=3*dm/(16*Real.pi*G*L^3)
def injectedCharge(L G da:ℝ):ℝ:=da/(8*Real.pi*G*L^2)
theorem true_power {L G r:ℝ}(lp:0<L)(gp:0<G)(rp:0<r)(a dm da:ℝ):
    power L G a dm da r=injectedEnergy L G dm-(a/(L*r^2))*injectedCharge L G da:=by
  unfold power raisedStress amplitude injectedEnergy injectedCharge
  simp
  field_simp [lp.ne',gp.ne',rp.ne',Real.pi_ne_zero];ring
theorem boundary_energy_charge_jets {L G t:ℝ}{m a:Time}{dm da:ℝ}
    (M:HasDerivAt m dm t)(A:HasDerivAt a da t):
    HasDerivAt (fun s=>3*m s/(16*Real.pi*G*L^3)) (injectedEnergy L G dm) t ∧
      HasDerivAt (fun s=>rhoR L G (a s)) (injectedCharge L G da) t:=
    ⟨(M.const_mul 3).div_const _,A.div_const _⟩
#print axioms actual_lorentz_action
#print axioms true_power
#print axioms boundary_energy_charge_jets
end AdS5CFT4.Gauge.RNVaidya
