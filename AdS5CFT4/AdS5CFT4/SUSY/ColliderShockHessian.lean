import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
/-! # Actual flat and hyperbolic shock derivatives
For a physical displacement t v, write a=|v|² and d=n·v. The first
derivative of the exact hyperbolic graviton profile
(sqrt(1+t²|v|²)-t n·v)^−3 is computed on a neighbourhood, then differentiated
again at the centre. The 5d flat photon/WFF comparison instead uses
the actual Coulomb profile 1/|r n+t v| in three transverse dimensions.
Only the tensor kinematics are proved here; the existence or value of
a WFF coupling in a particular N=4 string effective action is separate.
Hofman–Maldacena arXiv:0803.1467, equations (3.22), (4.7–9). -/
open Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.ShockHessian
def rad(a b c t:ℝ):=c+2*b*t+a*t^2
theorem radD(a b c t:ℝ):HasDerivAt (rad a b c) (2*b+2*a*t) t:=by
  unfold rad
  convert (((hasDerivAt_const t c).add ((hasDerivAt_id t).const_mul (2*b))).add (((hasDerivAt_id t).pow 2).const_mul a)) using 1
  · ext y;simp <;>ring
  · simp;ring
def root(a b c t:ℝ):=sqrt (rad a b c t)
theorem rootD(a b c t:ℝ)(R:0<rad a b c t):
    HasDerivAt (root a b c) ((b+a*t)/root a b c t) t:=by
  have H:0<root a b c t:=sqrt_pos.mpr R
  convert (Real.hasDerivAt_sqrt R.ne').comp t (radD a b c t) using 1
  · rfl
  · change (b+a*t)/sqrt (rad a b c t)=_
    field_simp [show sqrt (rad a b c t)≠0 from H.ne'] <;>ring
def h(a d t:ℝ):=(root a 0 1 t-d*t)⁻¹^3
def u(a d t:ℝ):=root a 0 1 t-d*t
def v(a d t:ℝ):=a*t/root a 0 1 t-d
theorem uD(a d t:ℝ)(R:0<rad a 0 1 t):HasDerivAt (u a d) (v a d t) t:=by
  convert (rootD a 0 1 t R).sub ((hasDerivAt_id t).const_mul d) using 1
  · ext y;simp [u,mul_comm]
  · simp [v]
theorem u0(a d:ℝ):u a d 0=1:=by simp [u,root,rad]
theorem v0(a d:ℝ):v a d 0= -d:=by simp [v]
theorem vD(a d:ℝ):HasDerivAt (v a d) a 0:=by
  have R:root a 0 1 0=1:=by simp [root,rad]
  have H:=(((hasDerivAt_id (0:ℝ)).const_mul a).div (rootD a 0 1 0 (by simp [rad])) (by simp [R])).sub_const d
  convert H using 1
  · ext y;simp [v,mul_comm]
  · simp [R]
theorem uD0(a d:ℝ):HasDerivAt (u a d) (-d) 0:=by simpa only [v0] using uD a d 0 (by simp [rad])
theorem hfirst(a d t:ℝ)(R:0<rad a 0 1 t)(U:u a d t≠0):
    HasDerivAt (h a d) (-3*v a d t/(u a d t)^4) t:=by
  have H:=((uD a d t R).inv U).pow 3
  convert H using 1
  · rfl
  · change -3*v a d t/(u a d t)^4=3*((u a d t)⁻¹)^2*(-v a d t/(u a d t)^2);field_simp [U] <;>ring
theorem hsecond(a d:ℝ):HasDerivAt (deriv (h a d)) (12*d^2-3*a) 0:=by
  have H:HasDerivAt (fun t↦(-3:ℝ)*v a d t/(u a d t)^4) (12*d^2-3*a) 0:=by
    convert ((vD a d).const_mul (-3)).div ((uD0 a d).pow 4) (by simp [u0]) using 1
    simp [Pi.pow_apply,u0,v0];ring
  have R:Continuous (rad a 0 1):=by unfold rad;fun_prop
  have U:Continuous (u a d):=by unfold u root rad;fun_prop
  have T:∀ᶠ t in 𝓝 (0:ℝ),0<rad a 0 1 t:=R.continuousAt.tendsto.eventually (isOpen_Ioi.mem_nhds (show rad a 0 1 0∈Ioi (0:ℝ) by simp [rad]))
  have V:∀ᶠ t in 𝓝 (0:ℝ),0<u a d t:=U.continuousAt.tendsto.eventually (isOpen_Ioi.mem_nhds (show u a d 0∈Ioi (0:ℝ) by simp [u0]))
  apply H.congr_of_eventuallyEq
  filter_upwards [T,V] with t ht hu;exact (hfirst a d t ht hu.ne').deriv
def flat(a b c t:ℝ):=(root a b c t)⁻¹
theorem flatFirst(a b c t:ℝ)(R:0<rad a b c t):
    HasDerivAt (flat a b c) (-(b+a*t)/(root a b c t)^3) t:=by
  have U:(root a b c t)≠0:=(sqrt_pos.mpr R).ne'
  convert (rootD a b c t R).inv U using 1
  · rfl
  · field_simp [U] <;>ring
theorem flatSecond(a b r:ℝ)(h:0<r):
    HasDerivAt (deriv (flat a b (r^2))) (3*b^2/r^5-a/r^3) 0:=by
  have R:root a b (r^2) 0=r:=by simp [root,rad,sqrt_sq h.le]
  have P:0<rad a b (r^2) 0:=by simpa [rad] using sq_pos_of_pos h
  have H:HasDerivAt (fun t:ℝ↦-(b+a*t)/(root a b (r^2) t)^3) (3*b^2/r^5-a/r^3) 0:=by
    convert ((((hasDerivAt_id (0:ℝ)).const_mul a).const_add b).neg).div ((rootD a b (r^2) 0 P).pow 3) (by simp [R,h.ne']) using 1
    · ext t;simp [mul_comm,add_comm]
    · simp [R];field_simp [h.ne'];ring
  have C:Continuous (rad a b (r^2)):=by unfold rad;fun_prop
  have T:∀ᶠ t in 𝓝 (0:ℝ),0<rad a b (r^2) t:=C.continuousAt.tendsto.eventually (isOpen_Ioi.mem_nhds P)
  apply H.congr_of_eventuallyEq
  filter_upwards [T] with t ht;exact (flatFirst a b (r^2) t ht).deriv
#print axioms hsecond
#print axioms flatSecond
end AdS5CFT4.SUSY.ShockHessian
