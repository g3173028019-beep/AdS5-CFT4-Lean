import AdS5CFT4.Moduli.SphereSTUDualLegendre
/-! In AdS-radius units (L=1), consider a family of actual
static-radial angular Legendre states whose shifted canonical
charge is p−a=r². We do not require a radial force equilibrium:
they are admissible classical initial configurations furnishing
a test sequence for the grand-canonical probe energy. Exact
rationalization obtains its linear and constant UV terms. -/
noncomputable section
namespace AdS5CFT4.Moduli.SphereSTUDualProbe
open Real SphereSTUOne Filter Set
open scoped Topology

def trialCharge(q h r:ℝ):ℝ:=shift 1 q h+r^2
def trialEnergy(q h r:ℝ):ℝ:=reducedEnergy 1 q h r 0 (trialCharge q h r)
def Ainf(q h:ℝ):ℝ:=potential 1 h q
def t(q r:ℝ):ℝ:=1/(r^2+q)
def arg(q h r:ℝ):ℝ:=
  (1+(1-mAt 1 q h/r^2)*t q r)*(1+t q r)
def W(q h r:ℝ):ℝ:=sqrt (arg q h r)
def rem(q h r:ℝ):ℝ:=
 q^2/(r^2+q)-q-
   mAt 1 q h*r^2/(r^2+q)*(1+t q r)/(W q h r+1+t q r)+
   aAt 1 q h*r^2/(r^2+q)+h^4
def remLimit(q h:ℝ):ℝ:= -q-mAt 1 q h/2+aAt 1 q h+h^4

theorem actual_trial_admissible{q h r:ℝ}(qp:0≤q)(hp:0<h)(hr:h<r):
    0<velocityGap 1 q h r 0 (velocity 1 q h r 0 (trialCharge q h r)) ∧
    charge 1 q h r 0 (velocity 1 q h r 0 (trialCharge q h r))=trialCharge q h r:=by
  have A:0<clock 1 q h r 0:=by
    unfold clock
    simp
    exact div_pos (exterior_positive one_pos hp hr qp) (H_pos qp (hp.trans hr))
  exact actual_fixed_velocity one_pos qp (hp.trans hr) A _

theorem wedge_root_one{q h r:ℝ}(qp:0≤q)(hp:0<h)(hr:h<r):
    arg q h r =
      (f 1 (mAt 1 q h) q r/H q r/r^2)*(1+1/(H q r*r^2)):=by
  have rp:=hp.trans hr
  have P:=H_pos qp rp
  unfold arg t f H
  norm_num
  field_simp [rp.ne',(denom_pos qp rp).ne',P.ne'] <;>ring

theorem arg_positive{q h r:ℝ}(qp:0≤q)(hp:0<h)(hr:h<r):0<arg q h r:=by
  rw [wedge_root_one qp hp hr]
  have rp:=hp.trans hr
  positivity [exterior_positive one_pos hp hr qp,H_pos qp (hp.trans hr)]

theorem trial_sqrt{q h r:ℝ}(qp:0≤q)(hp:0<h)(hr:h<r):
    sqrt (f 1 (mAt 1 q h) q r/H q r)*massEff 1 q h r (trialCharge q h r)=r^4*W q h r:=by
  have rp:=hp.trans hr
  have P:=H_pos qp rp
  have F:=exterior_positive one_pos hp hr qp
  have E:0<arg q h r:=arg_positive qp hp hr
  unfold massEff trialCharge B W
  simp only [one_pow,one_mul,add_sub_cancel_left]
  rw [←sqrt_mul (div_pos F P).le]
  symm
  -- Compare squares, both of the actual roots nonnegative.
  apply (sq_eq_sq₀ (by positivity) (sqrt_nonneg _)).mp
  rw [mul_pow,sq_sqrt E.le,sq_sqrt (by positivity)]
  rw [wedge_root_one qp hp hr]
  have rp:=hp.trans hr
  field_simp [rp.ne',P.ne'] <;>ring

theorem true_trial_energy{q h r:ℝ}(qp:0≤q)(hp:0<h)(hr:h<r):
    trialEnergy q h r=r^4*(W q h r-1)+h^4-r^2*(Ainf q h-aAt 1 q h/(r^2+q)):=by
  unfold trialEnergy
  rw [static_energy_formula,trial_sqrt qp hp hr]
  unfold Ct trialCharge gauge phi reciprocal Ainf potential
  ring

theorem W_rational{q h r:ℝ}(qp:0≤q)(hp:0<h)(hr:h<r):
    W q h r-(1+t q r)=
      - (mAt 1 q h/r^2*t q r*(1+t q r))/(W q h r+1+t q r):=by
  have rp:=hp.trans hr
  have P:0<W q h r:=sqrt_pos.mpr (arg_positive qp hp hr)
  have tP:0<t q r:=by unfold t;positivity
  have E:0<W q h r+1+t q r:=by positivity
  apply (eq_div_iff E.ne').mpr
  calc
    _=W q h r^2-(1+t q r)^2:=by ring
    _=_:=by rw [show W q h r^2=arg q h r from sq_sqrt (arg_positive qp hp hr).le];unfold arg;ring

theorem exact_trial_remainder{q h r:ℝ}(qp:0≤q)(hp:0<h)(hr:h<r):
    trialEnergy q h r=(1-Ainf q h)*r^2+rem q h r:=by
  have rp:=hp.trans hr
  have B:=denom_pos qp rp
  have P:0<W q h r+1+t q r:=by unfold W t;positivity
  rw [true_trial_energy qp hp hr,show W q h r-1=(W q h r-(1+t q r))+t q r by ring,W_rational qp hp hr]
  unfold rem t
  change 0<W q h r+1+1/(r^2+q) at P
  field_simp [rp.ne',B.ne',P.ne'] <;>ring

#print axioms actual_trial_admissible
#print axioms true_trial_energy
#print axioms exact_trial_remainder
end AdS5CFT4.Moduli.SphereSTUDualProbe
