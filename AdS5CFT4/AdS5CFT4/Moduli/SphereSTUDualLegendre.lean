import AdS5CFT4.Moduli.SphereSTUDualFlux
import AdS5CFT4.Protected.D3Hamiltonian
/-! Fixed angular charge of the charged spherical D3 probe. Both
the RR shift in canonical angular momentum and the metric's
genuine Cartan connection are retained. Routhian is a coordinate
time energy at zero radial velocity, not affine geodesic energy. -/
noncomputable section
namespace AdS5CFT4.Moduli.SphereSTUDualProbe
open Real SphereSTUOne
open AdS5CFT4.Protected.D3

def clock(L q h r v:ℝ):ℝ:=
  f L (mAt L q h) q r/H q r-v^2/f L (mAt L q h) q r
def B(L q r:ℝ):ℝ:=L^2*H q r
def shift(L q h:ℝ):ℝ:=L^2*aAt L q h
def gauge(L q h r:ℝ):ℝ:=phi L q h r/L
def lag(L q h r v ν:ℝ):ℝ:=
  genericL (r^3) (clock L q h r v) (B L q r) (shift L q h)
    (Ct L h r-shift L q h*gauge L q h r) (ν+gauge L q h r)
def charge(L q h r v ν:ℝ):ℝ:=
  momentum (r^3) (clock L q h r v) (B L q r) (shift L q h) (ν+gauge L q h r)
def massEff(L q h r p:ℝ):ℝ:=sqrt (r^6+(p-shift L q h)^2/B L q r)
def reducedEnergy(L q h r v p:ℝ):ℝ:=
  sqrt (clock L q h r v)*massEff L q h r p-Ct L h r-(p-shift L q h)*gauge L q h r
def velocity(L q h r v p:ℝ):ℝ:=
  sqrt (clock L q h r v)*(p-shift L q h)/(B L q r*massEff L q h r p)-gauge L q h r

theorem lag_physical{L q h r v ν:ℝ}(qp:0≤q)(rp:0<r)(V:0≤velocityGap L q h r v ν):
    lag L q h r v ν= -sqrt (-(induced L q h r v ν).det)+WZ L q h r ν:=by
  rw [original_DBI_sqrt qp rp V,actual_WZ]
  unfold lag genericL B clock velocityGap shift gauge Ct
  ring

theorem true_charge_jet{L q h r v ν:ℝ}(V:0<velocityGap L q h r v ν):
    HasDerivAt (lag L q h r v) (charge L q h r v ν) ν:=by
  have D:=canonical (r^3) (clock L q h r v) (B L q r) (shift L q h)
     (Ct L h r-shift L q h*gauge L q h r) (ν+gauge L q h r) V
  convert D.comp ν ((hasDerivAt_id' ν).add_const (gauge L q h r)) using 1
  all_goals first | rfl | simp [charge]

theorem positive_B{L q r:ℝ}(Lp:0<L)(qp:0≤q)(rp:0<r):0<B L q r:=by
  unfold B;positivity [H_pos qp rp]

theorem mEff_sq{L q h r p:ℝ}(Lp:0<L)(qp:0≤q)(rp:0<r):
    massEff L q h r p^2=r^6+(p-shift L q h)^2/B L q r:=by
  unfold massEff
  exact sq_sqrt (by positivity [positive_B Lp qp rp])
theorem mEff_pos{L q h r p:ℝ}(Lp:0<L)(qp:0≤q)(rp:0<r):0<massEff L q h r p:=by
  unfold massEff
  positivity [positive_B Lp qp rp]

theorem actual_fixed_velocity{L q h r v:ℝ}(Lp:0<L)(qp:0≤q)(rp:0<r)
    (A:0<clock L q h r v)(p:ℝ):
    0<velocityGap L q h r v (velocity L q h r v p) ∧
    charge L q h r v (velocity L q h r v p)=p:=by
  have BB:=positive_B Lp qp rp
  have MM:=mEff_pos (h:=h) (p:=p) Lp qp rp
  have SS:=mEff_sq (h:=h) (p:=p) Lp qp rp
  have VV:velocity L q h r v p+gauge L q h r=
    sqrt (clock L q h r v)*(p-shift L q h)/(B L q r*massEff L q h r p):=by unfold velocity;ring
  have G:velocityGap L q h r v (velocity L q h r v p)=clock L q h r v*r^6/(massEff L q h r p)^2:=by
    change clock L q h r v-B L q r*(velocity L q h r v p+gauge L q h r)^2=_
    rw [VV]
    simp only [div_pow,mul_pow,sq_sqrt A.le,SS]
    have Q:0<r^6+(p-shift L q h)^2/B L q r:=by positivity
    field_simp [BB.ne',Q.ne'] <;>ring
  refine ⟨by rw [G];positivity,?_⟩
  unfold charge momentum
  change r^3*B L q r*(velocity L q h r v p+gauge L q h r)/
    sqrt (velocityGap L q h r v (velocity L q h r v p))+shift L q h=p
  rw [VV,G,sqrt_div (by positivity),sqrt_mul A.le,show r^6=(r^3)^2 by ring,sqrt_sq (pow_nonneg rp.le 3),sqrt_sq MM.le]
  field_simp [BB.ne',MM.ne',rp.ne',(sqrt_pos.mpr A).ne'] <;>ring

theorem actual_legendre{L q h r v ν:ℝ}(Lp:0<L)(qp:0≤q)(rp:0<r)(A:0<clock L q h r v)
    (V:0<velocityGap L q h r v ν):
    ν*charge L q h r v ν-lag L q h r v ν=reducedEnergy L q h r v (charge L q h r v ν):=by
  let M:=r^3
  let AA:=clock L q h r v
  let BB:=B L q r
  let ww:=shift L q h
  let vv:=Ct L h r-shift L q h*gauge L q h r
  let nn:=ν+gauge L q h r
  have HH:=mass_shell M AA BB ww vv nn (positive_B Lp qp rp).ne' V
  have EE:=energy_velocity M AA BB ww vv nn V
  have P:0≤energy M AA BB ww vv nn+vv:=by rw [EE];unfold M AA BB nn;positivity
  have S:=congrArg sqrt HH
  rw [sqrt_sq P,sqrt_mul A.le,show M^2=r^6 by unfold M;ring] at S
  change energy M AA BB ww vv nn+vv=sqrt AA*massEff L q h r (charge L q h r v ν) at S
  unfold M AA BB ww vv nn energy at S
  unfold reducedEnergy lag charge at *
  linear_combination S

theorem static_energy_formula(L q h r p:ℝ):
    reducedEnergy L q h r 0 p=
     sqrt (f L (mAt L q h) q r/H q r)*massEff L q h r p-Ct L h r-
     (p-shift L q h)*gauge L q h r:=by
  simp [reducedEnergy,clock]

#print axioms lag_physical
#print axioms true_charge_jet
#print axioms actual_fixed_velocity
#print axioms actual_legendre
end AdS5CFT4.Moduli.SphereSTUDualProbe
