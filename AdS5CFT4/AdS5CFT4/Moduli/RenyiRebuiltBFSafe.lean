import AdS5CFT4.Localization.ReplicaBlackHole
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Prod
/-! Post-CP3 reconstruction of the nonseparable stable BF sector.
The proof uses the true r³f weight and H³ spherical measure
sinh²s. No gap is assumed for gravity modes, no artificial confining
boundary is added; any compact test box can be used. -/
noncomputable section
namespace AdS5CFT4.Moduli.RenyiRebuilt
open Real Set Filter MeasureTheory AdS5CFT4.Localization.ReplicaBlackHole
open scoped Topology Interval
theorem near_q_radius {q:ℝ}(qp:0<q)(qs:q≤sqrt 3):3/4≤H q^2:=by
  have hp:=hpos qp
  have S:=smooth_eq qp
  have ne:=nonextreme qp
  have c:=sq_sqrt (show 0≤(3:ℝ) by norm_num)
  have p:0<sqrt (3:ℝ):=by positivity
  by_contra! h
  have lo:H q<sqrt (3:ℝ)/2:=by
    apply (sq_lt_sq₀ hp.le (by positivity)).mp
    rw [div_pow,c];nlinarith only [h]
  have a:0<sqrt (3:ℝ)/2-H q:=sub_pos.mpr lo
  have b:0<2*H q*sqrt 3+2:=by positivity
  have j:=mul_pos a b
  have k:=mul_le_mul_of_nonneg_right qs ne.le
  nlinarith only [j,k,S,c,congrArg (fun x:ℝ=>H q*x) c]
theorem radial_cost_pos {q r:ℝ}(qp:0<q)(qs:q≤sqrt 3)(hr:H q≤r):
    0≤r+4*mass (H q)/r:=by
  have rp:0<r:=(hpos qp).trans_le hr
  have h:=near_q_radius qp qs
  have j:=mul_nonneg (sq_nonneg (H q)) (show 0≤4*(H q)^2-3 by linarith)
  rw [show r+4*mass (H q)/r=(r^2+4*mass (H q))/r from by field_simp [rp.ne'] <;>ring]
  apply div_nonneg _ rp.le
  unfold mass;nlinarith only [j,pow_le_pow_left₀ (hpos qp).le hr 2]
def radialWork(m:ℝ)(u:ℝ→ℝ)(r:ℝ):ℝ:=2*r^2*f m r*(u r)^2
def radialSq(m:ℝ)(u:ℝ→ℝ)(r:ℝ):ℝ:=
  r^3*f m r*(deriv u r+2*u r/r)^2+(r+4*m/r)*u r^2
def radialBare(m:ℝ)(u:ℝ→ℝ)(r:ℝ):ℝ:=r^3*f m r*(deriv u r)^2+(r-4*r^3)*u r^2
def angularWork(u:ℝ→ℝ)(s:ℝ):ℝ:=sinh s*cosh s*(u s)^2
def angularSq(u:ℝ→ℝ)(s:ℝ):ℝ:=deriv (fun v=>sinh v*u v) s^2+(sinh s*u s)^2
theorem radial_id {m r:ℝ}{u:ℝ→ℝ}(rp:0<r)(du:DifferentiableAt ℝ u r):
    HasDerivAt (radialWork m u) (radialSq m u r-radialBare m u r) r:=by
  have a:HasDerivAt (fun v=>2*v^2*f m v) (8*r^3-4*r) r:=by
    apply ((((hasDerivAt_pow 2 r).const_mul 2)).mul (f_der rp m)).congr_deriv
    simp [f,fd];field_simp [rp.ne'] <;>ring
  have b:=a.mul (du.hasDerivAt.pow 2)
  apply b.congr_deriv
  simp only [radialSq,radialBare,f,Pi.pow_apply]
  field_simp [rp.ne'];ring
theorem angular_id {s:ℝ}{u:ℝ→ℝ}(du:DifferentiableAt ℝ u s):
    HasDerivAt (angularWork u) (angularSq u s-(sinh s)^2*(deriv u s)^2) s:=by
  have v:=((hasDerivAt_sinh s).mul du.hasDerivAt)
  have e:deriv (fun v=>sinh v*u v) s=cosh s*u s+sinh s*deriv u s:=v.deriv
  apply ((((hasDerivAt_sinh s).mul (hasDerivAt_cosh s)).mul (du.hasDerivAt.pow 2))).congr_deriv
  simp only [angularSq,e,Pi.pow_apply,Pi.mul_apply];ring
theorem angular_hardy {a b:ℝ}(ab:a≤b)(u:ℝ→ℝ)(du:Differentiable ℝ u)
    (c:Continuous (deriv u))(zeroA:u a=0)(zeroB:u b=0):
    (∫s in a..b,(sinh s*u s)^2)≤∫s in a..b,(sinh s)^2*(deriv u s)^2:=by
  have U:=du.continuous
  have e:∀s,deriv (fun v=>sinh v*u v) s=cosh s*u s+sinh s*deriv u s:=fun s=>((hasDerivAt_sinh s).mul (du s).hasDerivAt).deriv
  have V:Continuous (fun s=>deriv (fun v=>sinh v*u v) s):=by simp_rw [e];exact (continuous_cosh.mul U).add (continuous_sinh.mul c)
  have sqc:Continuous (angularSq u):=(V.pow 2).add ((continuous_sinh.mul U).pow 2)
  have g:Continuous (fun s=>(sinh s)^2*(deriv u s)^2):=(continuous_sinh.pow 2).mul (c.pow 2)
  have w:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>angular_id (du s)) ((sqc.sub g).intervalIntegrable a b)
  rw [intervalIntegral.integral_sub (sqc.intervalIntegrable a b) (g.intervalIntegrable a b)] at w
  simp [angularWork,zeroA,zeroB] at w
  unfold angularSq at w
  have A:IntervalIntegrable (fun s=>deriv (fun v=>sinh v*u v) s^2) volume a b:=(V.pow 2).intervalIntegrable _ _
  have B:IntervalIntegrable (fun s=>(sinh s*u s)^2) volume a b:=((continuous_sinh.mul U).pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_add A B] at w
  have p:=intervalIntegral.integral_nonneg (μ:=volume) ab (fun s _=>sq_nonneg (deriv (fun v=>sinh v*u v) s))
  linarith only [w,p]
theorem radial_safe {q a b:ℝ}(qp:0<q)(qs:q≤sqrt 3)(lo:H q<a)(ab:a≤b)
    (u:ℝ→ℝ)(du:Differentiable ℝ u)(c:Continuous (deriv u))(za:u a=0)(zb:u b=0):
    0≤∫r in a..b,radialBare (mass (H q)) u r:=by
  let m:=mass (H q)
  have ap:0<a:=(hpos qp).trans lo
  have U:=du.continuous
  have nc:∀r∈Icc a b,r≠0:=fun r hr=>(ap.trans_le hr.1).ne'
  have W:ContinuousOn (f m) (Icc a b):=continuousOn_id.pow 2 |>.sub continuousOn_const |>.sub (continuousOn_const.div (continuousOn_id.pow 2) (fun r hr=>by change r^2≠0;exact pow_ne_zero _ (nc r hr)))
  have P:ContinuousOn (fun r=>r+4*m/r) (Icc a b):=continuousOn_id.add (continuousOn_const.div continuousOn_id nc)
  have Z:ContinuousOn (fun r=>deriv u r+2*u r/r) (Icc a b):=c.continuousOn.add ((U.const_mul 2).continuousOn.div continuousOn_id nc)
  have A:ContinuousOn (radialBare m u) (Icc a b):=by unfold radialBare;exact ((continuousOn_id.pow 3).mul W |>.mul (c.pow 2).continuousOn).add (((continuous_id.sub ((continuous_id.pow 3).const_mul 4)).mul (U.pow 2)).continuousOn)
  have B:ContinuousOn (radialSq m u) (Icc a b):=by unfold radialSq;exact ((continuousOn_id.pow 3).mul W |>.mul (Z.pow 2)).add (P.mul (U.pow 2).continuousOn)
  have ai:=A.intervalIntegrable_of_Icc (μ:=volume) ab
  have bi:=B.intervalIntegrable_of_Icc (μ:=volume) ab
  have w:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr=>radial_id (m:=m) (ap.trans_le ((by simpa [uIcc_of_le ab] using hr:r∈Icc a b).1)) (du r)) (bi.sub ai)
  rw [intervalIntegral.integral_sub bi ai] at w
  simp [radialWork,za,zb] at w
  have p:0≤∫r in a..b,radialSq m u r:=by
    apply intervalIntegral.integral_nonneg ab;intro r hr
    unfold radialSq;apply add_nonneg
    · have x:=exterior qp (lo.trans_le hr.1)
      exact mul_nonneg (mul_nonneg (pow_nonneg (ap.trans_le hr.1).le 3) x.le) (sq_nonneg _)
    · exact mul_nonneg (radial_cost_pos qp qs (lo.le.trans hr.1)) (sq_nonneg _)
  change 0≤∫r in a..b,radialBare m u r
  linarith only [p,w]
#print axioms angular_hardy
#print axioms radial_safe
end AdS5CFT4.Moduli.RenyiRebuilt
