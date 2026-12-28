import AdS5CFT4.Gauge.CCLPTwoImplicit
/-! Full independent pair first jets on the actual constrained branch,
and largest-real-positive-root/positive-temperature selection. -/
noncomputable section
namespace AdS5CFT4.Gauge.CCLPTwoFixed
open Real Filter Set AdS5CFT4.SUSY.IndexHorizon
open scoped Topology

def px(c d mv x:ℝ):ℝ:=(x+c^2)*(x+d^2)+(1+x)*(2*x+c^2+d^2)-2*mv
def curvature0(a b:ℝ):ℝ:=6*x0 a b+2*(1+a^2+b^2)
def xiC(g:ℝ→W)(x:ℝ):ℝ:=X (g x).1
def xiD(g:ℝ→W)(x:ℝ):ℝ:=X (g x).2
def qAlong(a b:ℝ)(g:ℝ→W)(x:ℝ):ℝ:=q a b (g x).1 (g x).2
def mAlong(a b:ℝ)(g:ℝ→W)(x:ℝ):ℝ:=m a b (g x).1 (g x).2

theorem base_x_pos {a b:ℝ}(ap:0<a)(bp:0<b):0<x0 a b:=by unfold x0 rad2;positivity

theorem spin_jets {a b:ℝ}{g:ℝ→W}(gd:HasDerivAt g (0:W) (x0 a b)):
    HasDerivAt (fun x=>(g x).1) 0 (x0 a b) ∧ HasDerivAt (fun x=>(g x).2) 0 (x0 a b) ∧
    HasDerivAt (xiC g) 0 (x0 a b) ∧ HasDerivAt (xiD g) 0 (x0 a b):=by
  have C:HasDerivAt (fun x=>(g x).1) 0 (x0 a b):=by simpa using gd.hasFDerivAt.fst.hasDerivAt
  have D:HasDerivAt (fun x=>(g x).2) 0 (x0 a b):=by simpa using gd.hasFDerivAt.snd.hasDerivAt
  refine ⟨C,D,?_,?_⟩
  · apply ((C.fun_pow 2).const_sub 1).congr_deriv
    ring
  · apply ((D.fun_pow 2).const_sub 1).congr_deriv
    ring

theorem along_two_parameters {a b:ℝ}(ap:0<a)(au:a<1)(bp:0<b)(bu:b<1)
    {g:ℝ→W}(G0:g (x0 a b)=(a,b))(gd:HasDerivAt g (0:W) (x0 a b)):
    HasDerivAt (qAlong a b g) 0 (x0 a b) ∧ HasDerivAt (mAlong a b g) 0 (x0 a b) ∧
    qAlong a b g (x0 a b)=q0 a b ∧ mAlong a b g (x0 a b)=m0 a b:=by
  obtain ⟨C,D,XC,XD⟩:=spin_jets gd
  have Q:HasDerivAt (qAlong a b g) 0 (x0 a b):=by
    apply ((XC.const_mul (qb a b)).mul XD).congr_deriv
    ring
  have J:=((XC.fun_pow 2).const_mul (ja a b)).mul XD
  have Z:=((Q.mul D).mul ((C.fun_pow 2).const_add 1))
  have S:=C.const_mul 2
  have Sn:2*(g (x0 a b)).1≠0:=by rw [G0];positivity
  have M:HasDerivAt (mAlong a b g) 0 (x0 a b):=by
    apply ((J.sub Z).div S Sn).congr_deriv
    simp
  exact ⟨Q,M,by simp only [qAlong,G0,(base_parameters ap au bp bu).1],
    by simp only [mAlong,G0,(base_parameters ap au bp bu).2]⟩

theorem actual_radial_jet(c d qv mv x:ℝ):HasDerivAt (radial c d qv mv) (px c d mv x) x:=by
  have J:=hasDerivAt_id' x
  have U:=(((J.add_const (c^2)).mul (J.add_const (d^2))).mul (J.const_add 1))
  have D:=((U.add_const (qv^2)).add_const (2*c*d*qv)).sub (J.const_mul (2*mv))
  apply D.congr_deriv
  unfold px
  simp only [Pi.mul_apply]
  ring

theorem temp_horizon_identity(c d qv mv x:ℝ)(h:radial c d qv mv x=0):
    tempNum c d qv x=x*px c d mv x:=by
  unfold tempNum px radial at *
  linear_combination -h

theorem base_px(a b:ℝ):px a b (m0 a b) (x0 a b)=0:=by
  simp only [px,m0,q0,x0,rad2];ring

theorem actual_along_radial_slope {a b:ℝ}(ap:0<a)(au:a<1)(bp:0<b)(bu:b<1)
    {g:ℝ→W}(G0:g (x0 a b)=(a,b))(gd:HasDerivAt g (0:W) (x0 a b)):
    HasDerivAt (fun x=>px (g x).1 (g x).2 (mAlong a b g x) x) (curvature0 a b) (x0 a b):=by
  obtain ⟨C,D,_,_⟩:=spin_jets gd
  have J:=hasDerivAt_id' (x0 a b)
  have L:=J.add (C.fun_pow 2)
  have R:=J.add (D.fun_pow 2)
  have M:= (along_two_parameters ap au bp bu G0 gd).2.1
  have H:=((L.mul R).add ((J.const_add 1).mul (((J.const_mul 2).add (C.fun_pow 2)).add (D.fun_pow 2)))).sub (M.const_mul 2)
  apply H.congr_deriv
  simp only [Pi.add_apply,G0]
  unfold curvature0
  ring

theorem outer_simple {a b:ℝ}(ap:0<a)(au:a<1)(bp:0<b)(bu:b<1)
    {g:ℝ→W}(G0:g (x0 a b)=(a,b))(gd:HasDerivAt g (0:W) (x0 a b)):
    ∀ᶠ x in 𝓝[>] (x0 a b),0<px (g x).1 (g x).2 (mAlong a b g x) x:=by
  apply AdS5CFT4.Gauge.CCLPFixed.positive_right_jet (actual_along_radial_slope ap au bp bu G0 gd)
  · simp only [G0,mAlong,(base_parameters ap au bp bu).2,base_px]
  · have h:=base_x_pos ap bp
    unfold curvature0
    positivity

theorem actual_no_larger_root {c d qv mv x y:ℝ}(xp:0<x)(p:0<px c d mv x)
    (h:radial c d qv mv x=0)(xy:x<y):0<radial c d qv mv y:=by
  have yp:=xp.trans xy
  have J:0≤(y-x)^2*(1+c^2+d^2+2*x+y):=by positivity
  rw [show radial c d qv mv y=radial c d qv mv x+(y-x)*px c d mv x+
    (y-x)^2*(1+c^2+d^2+2*x+y) by unfold radial px;ring,h,zero_add]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr xy) p) J

#print axioms along_two_parameters
#print axioms outer_simple
#print axioms actual_no_larger_root
end AdS5CFT4.Gauge.CCLPTwoFixed
