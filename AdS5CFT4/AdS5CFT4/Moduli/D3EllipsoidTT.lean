import AdS5CFT4.Moduli.D3EllipsoidScalarEOM
import AdS5CFT4.Moduli.D3EllipsoidMetric
import AdS5CFT4.Moduli.RGShearEinstein
/-! Genuine transverse traceless tensor channel on the general
diagonal Coulomb branch wall. Conformal differentiation follows
the actual radial metric lapse. The Einstein shear equation in
proper radial coordinate was independently derived in the common
RGWall.Shear geometry; here transform it on this actual background
and read the corresponding Schrödinger potential. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Real Filter Finset
open scoped BigOperators Topology
def confRate (L:ℝ)(a:R6)(r:ℝ):ℝ:=-exp (A L a r)*properRate L a r
def confD (L:ℝ)(a:R6)(f:ℝ→ℝ)(r:ℝ):ℝ:=confRate L a r*deriv f r
def Bsum (a:R6)(r:ℝ):ℝ:=∑i:Fin 6,(axis a r i)⁻¹
def Csum (a:R6)(r:ℝ):ℝ:=∑i:Fin 6,(axis a r i)⁻¹^2
def potentialTT (L:ℝ)(a:R6)(r:ℝ):ℝ:=
    (3/2)*confD L a (confD L a (A L a)) r+(9/4)*(confD L a (A L a) r)^2
theorem actual_expA {L r:ℝ}(lp:0<L)(a:R6):exp (A L a r)=sqrt (q a r)/L:=by
  symm
  have E:exp (A L a r)^2=q a r/L^2:=by rw [←exp_nat_mul];norm_num;exact actual_warp lp a
  have p:=q_pos a r
  apply (sq_eq_sq₀ (by positivity) (exp_pos _).le).mp
  rw [div_pow,sq_sqrt p.le,E]
theorem actual_conformal_lapse {L r:ℝ}(lp:0<L)(rp:0<r)(a:R6):
    confRate L a r= -(q a r*sqrt (q a r))/(L^2*r):=by
  unfold confRate properRate
  rw [actual_expA lp];ring
theorem actual_metric_conformal {L r:ℝ}(lp:0<L)(rp:0<r)(a:R6)(v w:FourTangent)(dz dz':ℝ):
    metric5 L a r v w (confRate L a r*dz) (confRate L a r*dz')=
      exp (2*A L a r)*(minkowski4 v w+dz*dz'):=by
  rw [actual_conformal_lapse lp rp a,actual_warp lp a]
  unfold metric5
  field_simp [lp.ne',rp.ne',(q_pos a r).ne']
  ring_nf
  rw [sq_sqrt (q_pos a r).le]
theorem confD_proper (L:ℝ)(a:R6)(f:ℝ→ℝ)(r:ℝ):
    confD L a f r= -exp (A L a r)*properD L a f r:=by
  unfold confD confRate properD;ring
theorem A_diff {L r:ℝ}{a:R6}(an:∀i,0≤a i)(rp:0<r):DifferentiableAt ℝ (A L a) r:=
  (((logQ_jet an rp).div_const 2).sub_const (log L)).differentiableAt
theorem actual_confD2 {L r:ℝ}{a:R6}(an:∀i,0≤a i)(rp:0<r){f:ℝ→ℝ}
    (hf:DifferentiableAt ℝ (properD L a f) r):
    confD L a (confD L a f) r=exp (2*A L a r)*
      (properD L a (properD L a f) r+properD L a (A L a) r*properD L a f r):=by
  have H:HasDerivAt (A L a) (deriv (A L a) r) r:=(A_diff an rp).hasDerivAt
  have F:=hf.hasDerivAt
  have eq:confD L a f=(fun x=> -exp (A L a x)*properD L a f x):=funext (confD_proper L a f)
  change confRate L a r*deriv (confD L a f) r=_
  have J:=(H.exp.neg).fun_mul F
  change HasDerivAt (fun x=> -exp (A L a x)*properD L a f x) _ r at J
  rw [eq,J.deriv]
  simp only [Function.comp_apply,Pi.neg_apply]
  unfold confRate properD
  rw [two_mul,exp_add]
  ring
theorem A_proper_diff {L r:ℝ}{a:R6}(lp:0<L)(an:∀i,0≤a i)(rp:0<r):
    DifferentiableAt ℝ (properD L a (A L a)) r:=by
  have h:HasDerivAt (W a) _ r:=HasDerivAt.fun_sum (u:=(univ:Finset (Fin 6))) (fun i _=>eig_jet an rp i)
  have hd:HasDerivAt (ARate L a) _ r:=h.div_const (6*L)
  have E:(properD L a (A L a))=ᶠ[𝓝 r] (ARate L a):=by
    filter_upwards [eventually_gt_nhds rp] with x hx
    exact actual_A_proper lp an hx
  exact (hd.congr_of_eventuallyEq E).differentiableAt
theorem W_axis (a:R6)(r:ℝ):W a r=q a r*Bsum a r:=by
  unfold W Bsum eig;rw [mul_sum];apply sum_congr rfl;intro i _;ring
theorem W2_axis (a:R6)(r:ℝ):W2 a r=q a r^2*Csum a r:=by
  unfold W2 Csum eig;rw [mul_sum];apply sum_congr rfl;intro i _;ring
/-- Exact potential made from the actual first and second
conformal derivatives, not an assumed infrared approximation. -/
theorem actual_TT_potential {L r:ℝ}{a:R6}(lp:0<L)(an:∀i,0≤a i)(rp:0<r):
    potentialTT L a r=q a r^3*(3*(Bsum a r)^2-8*Csum a r)/(16*L^4):=by
  have E:exp (A L a r)^2=exp (2*A L a r):=by rw [two_mul,exp_add,pow_two]
  have h:(-exp (A L a r)*ARate L a r)^2=exp (2*A L a r)*(ARate L a r)^2:=by
    rw [←E];ring
  unfold potentialTT
  rw [actual_confD2 an rp (A_proper_diff lp an rp),confD_proper,
      actual_second_A lp an rp,actual_A_proper lp an rp,h,actual_warp lp a]
  unfold ARate WRate
  rw [W_axis,W2_axis]
  field_simp [lp.ne'] <;>ring
theorem actual_TT_to_conformal {L r m:ℝ}{a:R6}{f:ℝ→ℝ}
    (an:∀i,0≤a i)(rp:0<r)(hf:DifferentiableAt ℝ (properD L a f) r):
    properD L a (properD L a f) r+4*properD L a (A L a) r*properD L a f r+
      m^2*exp (-2*A L a r)*f r=0 ↔
    confD L a (confD L a f) r+3*confD L a (A L a) r*confD L a f r+m^2*f r=0:=by
  rw [actual_confD2 an rp hf,confD_proper,confD_proper]
  have E:exp (2*A L a r)=exp (A L a r)^2:=by rw [two_mul,exp_add,pow_two]
  have I:exp (2*A L a r)*exp (-2*A L a r)=1:=by rw [←exp_add,show 2*A L a r+(-2*A L a r)=0 by ring,exp_zero]
  have h:exp (2*A L a r)*(m^2*exp (-2*A L a r)*f r)=m^2*f r:=by
    calc _=m^2*f r*(exp (2*A L a r)*exp (-2*A L a r)):=by ring
      _=_:=by rw [I,mul_one]
  have eq:exp (2*A L a r)*
      (properD L a (properD L a f) r+4*properD L a (A L a) r*properD L a f r+
        m^2*exp (-2*A L a r)*f r)=
    exp (2*A L a r)*(properD L a (properD L a f) r+properD L a (A L a) r*properD L a f r)+
      3*(-exp (A L a r)*properD L a (A L a) r)*(-exp (A L a r)*properD L a f r)+m^2*f r:=by
    rw [mul_add,h,E];ring
  rw [←eq,mul_eq_zero]
  simp
#print axioms actual_metric_conformal
#print axioms actual_TT_potential
#print axioms actual_TT_to_conformal
end AdS5CFT4.Moduli.Ellipsoid
