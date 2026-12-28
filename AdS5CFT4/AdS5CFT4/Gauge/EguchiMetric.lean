import AdS5CFT4.Gauge.EguchiFrameAlgebra
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! Clarkson--Mann hep-th/0508109 original Eguchi--Hanson-AdS5:
−g dt²+dr²/(fg)+r²[σ₁²+σ₂²+fσ₃²]/4,
f=1−a⁴/r⁴, g=1+r²/L². The actual quaternion frame is dual
to σ_i/2, so its scale factors are (r,r,r√f).
Real exterior r>a>0. All logarithmic/radial connection jets
below are derivatives of these actual scale fields. -/
noncomputable section
namespace AdS5CFT4.Gauge.Eguchi
open Real
open scoped BigOperators
def f(a r:ℝ):ℝ:=1-a^4/r^4
def g(L r:ℝ):ℝ:=1+r^2/L^2
def W(L a r:ℝ):ℝ:=sqrt (f a r*g L r)
def frameScale(L a r:ℝ):Ix→ℝ:=![sqrt (g L r),r,r,r*sqrt (f a r),1/W L a r]
def metric(L a r:ℝ)(i j:Ix):ℝ:=if i=j then η i*(frameScale L a r i)^2 else 0
def frameCoeff(L a r:ℝ)(i:Ix):ℝ:=(frameScale L a r i)⁻¹
theorem fpos {a r:ℝ}(ap:0<a)(rp:a<r):0<f a r:=by
  unfold f
  exact sub_pos.mpr ((div_lt_one (by positivity [ap.trans rp]:0<r^4)).mpr (pow_lt_pow_left₀ rp ap.le (by decide)))
theorem gpos(L r:ℝ):0<g L r:=by unfold g;positivity
theorem Wpos {L a r:ℝ}(ap:0<a)(rp:a<r):0<W L a r:=sqrt_pos.mpr (mul_pos (fpos ap rp) (gpos L r))
theorem frameScale_pos {L a r:ℝ}(ap:0<a)(rp:a<r)(i:Ix):0<frameScale L a r i:=by
  fin_cases i <;>simp [frameScale] <;>positivity [fpos ap rp,gpos L r,Wpos (L:=L) ap rp,ap.trans rp]
theorem actual_frame {L a r:ℝ}(ap:0<a)(rp:a<r)(i j:Ix):
    frameCoeff L a r i*metric L a r i j*frameCoeff L a r j=
      if i=j then η i else 0:=by
  unfold frameCoeff metric
  split_ifs with h
  · subst j;field_simp [(frameScale_pos ap rp i (L:=L)).ne']
  · ring
theorem f_jet {a r:ℝ}(rp:0<r):
    HasDerivAt (f a) (4*(1-f a r)/r) r:=by
  unfold f
  apply ((hasDerivAt_const r (1:ℝ)).sub ((hasDerivAt_const r (a^4)).div (hasDerivAt_pow 4 r) (by positivity))).congr_deriv
  norm_num
  field_simp [rp.ne'] <;>ring
theorem g_jet {L r:ℝ}(lp:0<L)(rp:0<r):
    HasDerivAt (g L) (2*(g L r-1)/r) r:=by
  unfold g
  apply (((hasDerivAt_pow 2 r).div_const (L^2)).const_add 1).congr_deriv
  norm_num
  field_simp [lp.ne',rp.ne'] <;>ring
def A(f g r:ℝ)(i:Ix):ℝ:=![ (g-1)/(r*g),1/r,1/r,(2-f)/(r*f),0] i
def AD(f g r:ℝ)(i:Ix):ℝ:=![(g-1)*(2-g)/(r^2*g^2),-1/r^2,-1/r^2,(f^2+6*f-8)/(r^2*f^2),0] i
def Wd(f g r:ℝ):ℝ:=(2*g-f*g-f)/r
def q(L a r:ℝ)(i:Ix):ℝ:=W L a r*A (f a r) (g L r) r i
def dq(L a r:ℝ)(i:Ix):ℝ:=Wd (f a r) (g L r) r*A (f a r) (g L r) r i+
  f a r*g L r*AD (f a r) (g L r) r i
def u(a r:ℝ):ℝ:=2*sqrt (f a r)/r
def v(a r:ℝ):ℝ:=2/(r*sqrt (f a r))
theorem sqrtg_jet {L a r:ℝ}(lp:0<L)(ap:0<a)(rp:a<r):
    HasDerivAt (fun u=>sqrt (g L u)) (sqrt (g L r)*A (f a r) (g L r) r 0) r:=by
  have G:=gpos L r
  apply ((g_jet lp (ap.trans rp)).sqrt G.ne').congr_deriv
  norm_num [A]
  field_simp [G.ne',(sqrt_pos.mpr G).ne',(ap.trans rp).ne']
  rw [sq_sqrt G.le]
  ring
theorem fiber_scale_jet {L a r:ℝ}(ap:0<a)(rp:a<r):
    HasDerivAt (fun u=>u*sqrt (f a u)) (r*sqrt (f a r)*A (f a r) (g L r) r 3) r:=by
  have F:=fpos ap rp
  apply ((hasDerivAt_id' r).mul ((f_jet (a:=a) (ap.trans rp)).sqrt F.ne')).congr_deriv
  norm_num [A]
  field_simp [(sqrt_pos.mpr F).ne',F.ne',(ap.trans rp).ne']
  rw [sq_sqrt F.le]
  ring
theorem actual_scale_jet {L a r:ℝ}(lp:0<L)(ap:0<a)(rp:a<r)(i:Ix)(hi:i≠4):
    HasDerivAt (fun u=>frameScale L a u i)
      (frameScale L a r i*A (f a r) (g L r) r i) r:=by
  fin_cases i
  · exact sqrtg_jet lp ap rp
  · simp [frameScale,A,(ap.trans rp).ne'];exact hasDerivAt_id' r
  · simp [frameScale,A,(ap.trans rp).ne'];exact hasDerivAt_id' r
  · exact fiber_scale_jet ap rp
  · contradiction
theorem original_inverse_scale_jet {L a r:ℝ}(lp:0<L)(ap:0<a)(rp:a<r)(i:Ix)(hi:i≠4):
    HasDerivAt (fun u=>frameCoeff L a u i)
      (-A (f a r) (g L r) r i*frameCoeff L a r i) r:=by
  unfold frameCoeff
  apply ((actual_scale_jet lp ap rp i hi).inv (frameScale_pos ap rp i (L:=L)).ne').congr_deriv
  field_simp [(frameScale_pos ap rp i (L:=L)).ne'] <;>ring
theorem actual_radial_frame_bracket {L a r:ℝ}(lp:0<L)(ap:0<a)(rp:a<r)(i:Ix)(hi:i≠4):
    W L a r*deriv (fun u=>frameCoeff L a u i) r= -q L a r i*frameCoeff L a r i:=by
  rw [(original_inverse_scale_jet lp ap rp i hi).deriv];unfold q;ring
theorem W_jet {L a r:ℝ}(lp:0<L)(ap:0<a)(rp:a<r):
    HasDerivAt (W L a) (Wd (f a r) (g L r) r/W L a r) r:=by
  have F:=fpos ap rp
  have G:=gpos L r
  have A:=((f_jet (a:=a) (ap.trans rp)).fun_mul (g_jet lp (ap.trans rp))).sqrt (mul_pos F G).ne'
  unfold W Wd
  apply A.congr_deriv
  field_simp [(ap.trans rp).ne',(sqrt_pos.mpr (mul_pos F G)).ne'] <;>ring
theorem A_jet {L a r:ℝ}(lp:0<L)(ap:0<a)(rp:a<r)(i:Ix):
    HasDerivAt (fun u=>A (f a u) (g L u) u i) (AD (f a r) (g L r) r i) r:=by
  have F:=fpos ap rp
  have G:=gpos L r
  have R:=ap.trans rp
  have gD:=g_jet lp R
  have fD:=f_jet (a:=a) R
  fin_cases i
  · norm_num [A,AD]
    apply ((gD.sub_const 1).div ((hasDerivAt_id' r).fun_mul gD) (by positivity)).congr_deriv
    field_simp [R.ne',G.ne'] <;>ring
  · norm_num [A,AD]
    apply ((hasDerivAt_id' r).inv R.ne').congr_deriv;ring
  · norm_num [A,AD]
    apply ((hasDerivAt_id' r).inv R.ne').congr_deriv;ring
  · norm_num [A,AD]
    apply ((fD.const_sub 2).div ((hasDerivAt_id' r).fun_mul fD) (by positivity)).congr_deriv
    field_simp [R.ne',F.ne'] <;>ring
  · norm_num [A,AD];exact hasDerivAt_const r 0
theorem actual_q_jet {L a r:ℝ}(lp:0<L)(ap:0<a)(rp:a<r)(i:Ix):
    W L a r*deriv (fun u=>q L a u i) r=dq L a r i:=by
  have F:=fpos ap rp
  have G:=gpos L r
  unfold q dq
  rw [((W_jet lp ap rp).fun_mul (A_jet lp ap rp i)).deriv]
  have Wp:=Wpos (L:=L) ap rp
  field_simp [Wp.ne']
  unfold W
  rw [sq_sqrt (mul_pos F G).le]
  ring
#print axioms actual_frame
#print axioms actual_radial_frame_bracket
#print axioms actual_q_jet
end AdS5CFT4.Gauge.Eguchi
