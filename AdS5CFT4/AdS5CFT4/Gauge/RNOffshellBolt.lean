import AdS5CFT4.Moduli.GlobalRNGeometry
/-! Actual smooth fixed-period off-shell equal-R spherical
AdS5 RN family at fixed canonical electric parameter a.
Lapse N=n(r)√f, n(h)=K/κ(h), n(∞)=1. The electric
potential will be chosen imaginary in Euclidean signature,
with canonical electric flux unchanged. The bolt disk is
smooth for every nearby positive-temperature horizon h. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNOffshell
open Real Set Filter
open AdS5CFT4.Moduli.Global.RN
open scoped Topology
def f(L h a r:ℝ):ℝ:=lapse L (mass L h a) a r
def fd(L h a r:ℝ):ℝ:=AdS5CFT4.Moduli.Charge.jetF L (mass L h a) a r
def fdd(L h a r:ℝ):ℝ:=AdS5CFT4.Moduli.Charge.jetFF L (mass L h a) a r
def d0(L h a:ℝ):ℝ:=1+2*h^2/L^2-qSq a/h^4
def κ(L h a:ℝ):ℝ:=d0 L h a/h
def c0(L h a K:ℝ):ℝ:=K/κ L h a
def n0(c h s:ℝ):ℝ:=1+(c-1)*h^4/(h^2+s)^2
def n(L h a K r:ℝ):ℝ:=n0 (c0 L h a K) h (r^2-h^2)
def N(L h a K r:ℝ):ℝ:=n L h a K r*sqrt (f L h a r)
def d(L h a s:ℝ):ℝ:=1+(s+2*h^2)/L^2-qSq a/(h^2*(h^2+s))
def d1(L h a s:ℝ):ℝ:=1/L^2+qSq a/(h^4*(h^2+s))
def n1(c h s:ℝ):ℝ:=(1-c)*(2*h^2+s)/(h^2+s)^2
theorem d_eq(L h a:ℝ){s:ℝ}(hh:0<h)(hs:0≤s):d L h a s=d0 L h a+s*d1 L h a s:=by
  unfold d d0 d1
  field_simp [hh.ne',show h^2+s≠0 by positivity]
  ring
theorem d_pos{L h a s:ℝ}(lp:0<L)(hp:0<h)(T:0<d0 L h a)(hs:0≤s):0<d L h a s:=by
  rw [d_eq L h a hp hs]
  have H:0≤d1 L h a s:=by unfold d1 qSq;positivity
  exact add_pos_of_pos_of_nonneg T (mul_nonneg hs H)
theorem κ_pos{L h a:ℝ}(hp:0<h)(T:0<d0 L h a):0<κ L h a:=div_pos T hp
theorem c0_pos{L h a K:ℝ}(hp:0<h)(T:0<d0 L h a)(kp:0<K):0<c0 L h a K:=div_pos kp (κ_pos hp T)
theorem n0_zero{c h:ℝ}(hp:0<h):n0 c h 0=c:=by
  unfold n0;field_simp [hp.ne'];ring
theorem n0_diff{c h s:ℝ}(hp:0<h)(hs:0≤s):n0 c h s=c+s*n1 c h s:=by
  unfold n0 n1
  field_simp [show h^2+s≠0 by positivity];ring
theorem n0_pos{c h s:ℝ}(hp:0<h)(cp:0<c)(hs:0≤s):0<n0 c h s:=by
  have H:0<h^2+s:=by positivity
  have B:0<h^4/(h^2+s)^2:=by positivity
  have C:h^4/(h^2+s)^2≤1:=(div_le_one (sq_pos_of_pos H)).mpr
    (by nlinarith only [sq_nonneg s,mul_nonneg (sq_nonneg h) hs])
  have E:n0 c h s=1-h^4/(h^2+s)^2+c*(h^4/(h^2+s)^2):=by unfold n0;ring
  rw [E]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr C) (mul_pos cp B)
theorem exact_f_factor{L h a r:ℝ}(lp:0<L)(hp:0<h)(rp:0<r):
    f L h a r=(r^2-h^2)*d L h a (r^2-h^2)/r^2:=by
  unfold f lapse mass AdS5CFT4.Moduli.Charge.blackF d qSq
  ring_nf
  field_simp [lp.ne',hp.ne',rp.ne'] <;>ring
theorem f_ext_pos{L h a r:ℝ}(lp:0<L)(hp:0<h)(T:0<d0 L h a)(hr:h<r):0<f L h a r:=by
  have H:0<r^2-h^2:=by nlinarith [mul_pos hp (sub_pos.mpr hr),sq_nonneg (r-h)]
  rw [exact_f_factor lp hp (hp.trans hr)]
  exact div_pos (mul_pos H (d_pos lp hp T H.le)) (sq_pos_of_pos (hp.trans hr))
theorem actual_f_jet(L h a:ℝ){r:ℝ}(rp:0<r):HasDerivAt (f L h a) (fd L h a r) r:=actual_lapse_jet _ _ _ rp
theorem actual_fd_jet(L h a:ℝ){r:ℝ}(rp:0<r):HasDerivAt (fd L h a) (fdd L h a r) r:=actual_lapse_second _ _ _ rp
theorem horizon_exact {L h:ℝ}(lp:0<L)(hp:0<h)(a:ℝ):
    f L h a h=0∧fd L h a h=2*κ L h a:=by
  have E:=charged_horizon lp hp a
  exact ⟨E.1,by unfold fd κ d0;rw [E.2.2];ring⟩
def radialA(L h a s:ℝ):ℝ:=1/d L h a s
def angularB(L h a K s:ℝ):ℝ:=d L h a s*n0 (c0 L h a K) h s^2/((h^2+s)*K^2)
def angularCorrection(L h a K s:ℝ):ℝ:=
  (d1 L h a s*n0 (c0 L h a K) h s^2*d0 L h a+
    (d0 L h a)^2*n1 (c0 L h a K) h s*(n0 (c0 L h a K) h s+c0 L h a K)-K^2)/
    ((h^2+s)*K^2*d0 L h a)
def radialC(L h a K s:ℝ):ℝ:= -d1 L h a s/(d L h a s*d0 L h a)-angularCorrection L h a K s
theorem actual_balance{L h a K s:ℝ}(lp:0<L)(hp:0<h)(T:0<d0 L h a)(kp:0<K)(hs:0≤s):
    angularB L h a K s+s*radialC L h a K s=radialA L h a s:=by
  have E:=d_eq L h a hp hs
  have F:=n0_diff (c:=c0 L h a K) hp hs
  have J: d0 L h a*c0 L h a K=K*h:=by unfold c0 κ;field_simp [hp.ne',T.ne'] <;>ring
  have B:angularB L h a K s=1/d0 L h a+s*angularCorrection L h a K s:=by
    unfold angularB angularCorrection
    field_simp [show h^2+s≠0 by positivity,kp.ne',T.ne']
    linear_combination
      (n0 (c0 L h a K) h s)^2*d0 L h a*E+
      (d0 L h a)^2*(n0 (c0 L h a K) h s+c0 L h a K)*F+
      (d0 L h a*c0 L h a K+K*h)*J
  rw [B];unfold radialC radialA
  field_simp [(d_pos lp hp T hs).ne',T.ne']
  linear_combination E
def cart(L h a K x y U V:ℝ):ℝ:=angularB L h a K (x^2+y^2)*(U^2+V^2)+
  radialC L h a K (x^2+y^2)*(x*U+y*V)^2
theorem actual_cartesian_polar{L h a K ρ:ℝ}(lp:0<L)(hp:0<h)(T:0<d0 L h a)(kp:0<K)(θ U V:ℝ):
    cart L h a K (ρ*cos θ) (ρ*sin θ) (cos θ*U-ρ*sin θ*V) (sin θ*U+ρ*cos θ*V)=
      radialA L h a (ρ^2)*U^2+ρ^2*angularB L h a K (ρ^2)*V^2:=by
  have I:=Real.cos_sq_add_sin_sq θ
  have E:(ρ*cos θ)^2+(ρ*sin θ)^2=ρ^2:=by linear_combination ρ^2*I
  have E1:(cos θ*U-ρ*sin θ*V)^2+(sin θ*U+ρ*cos θ*V)^2=U^2+ρ^2*V^2:=by
    linear_combination (U^2+ρ^2*V^2)*I
  have E2:ρ*cos θ*(cos θ*U-ρ*sin θ*V)+ρ*sin θ*(sin θ*U+ρ*cos θ*V)=ρ*U:=by
    linear_combination ρ*U*I
  unfold cart
  rw [E,E1,E2]
  linear_combination U^2*(actual_balance lp hp T kp (sq_nonneg ρ))
theorem actual_polar_pullback{L h a K ρ:ℝ}(lp:0<L)(hp:0<h)(T:0<d0 L h a)(kp:0<K)(rp:0<ρ):
    let r:=sqrt (h^2+ρ^2)
    (ρ/r)^2/f L h a r=radialA L h a (ρ^2)∧N L h a K r^2/K^2=ρ^2*angularB L h a K (ρ^2):=by
  dsimp only
  let r:=sqrt (h^2+ρ^2)
  have R:r^2=h^2+ρ^2:=sq_sqrt (by positivity)
  have R0:0<r:=sqrt_pos.mpr (by positivity)
  have H:h<r:=by
    by_contra! E
    nlinarith only [R,sq_pos_of_pos rp,mul_nonneg (sub_nonneg.mpr E) (add_nonneg hp.le R0.le)]
  change (ρ/r)^2/f L h a r=radialA L h a (ρ^2)∧N L h a K r^2/K^2=ρ^2*angularB L h a K (ρ^2)
  have F:=f_ext_pos lp hp T H
  rw [exact_f_factor lp hp R0,R,add_sub_cancel_left]
  constructor
  · unfold radialA
    field_simp [R0.ne',rp.ne',(d_pos lp hp T (sq_nonneg ρ)).ne']
    rw [R]
  · unfold N n angularB
    rw [mul_pow,sq_sqrt F.le,R,add_sub_cancel_left,exact_f_factor lp hp R0,R,add_sub_cancel_left]
    field_simp [kp.ne',show h^2+ρ^2≠0 by positivity]
theorem exact_saddle{L h a:ℝ}(hp:0<h)(T:0<d0 L h a)(r:ℝ):
    N L h a (κ L h a) r=sqrt (f L h a r):=by
  simp [N,n,n0,c0,(κ_pos hp T).ne']
#print axioms actual_balance
#print axioms actual_cartesian_polar
#print axioms actual_polar_pullback
end AdS5CFT4.Gauge.RNOffshell
