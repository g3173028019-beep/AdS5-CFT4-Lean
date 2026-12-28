import AdS5CFT4.Localization.RectangleBorelMeasured
import AdS5CFT4.Localization.DGWLattice
import Mathlib.MeasureTheory.Function.JacobianOneDim
/-! # The exact two branches of the modular Schwinger row
The physical positive integration coordinate is r=sqrt(t).
The variable u=(pr−q/r)/(p+q) covers the entire real line
bijectively. The other branch is r↦q/(pr). A genuine cleared
rational identity compares the independently obtained Gaussian
Borel density to the symmetrized modular row Jacobian.
-/
noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology
namespace AdS5CFT4.Localization.RectangleBorel
open DGWLattice

def phi(p q r:ℝ):ℝ:=(p*r-q/r)/(p+q)
def dphi(p q r:ℝ):ℝ:=(p+q/r^2)/(p+q)
def mirror(p q r:ℝ):ℝ:=q/(p*r)
def mJac(p q r:ℝ):ℝ:=q/(p*r^2)
def phiInv(p q u:ℝ):ℝ:=((p+q)*u+sqrt ((p+q)^2*u^2+4*p*q))/(2*p)

theorem phi_D(p q r:ℝ)(P:0<p)(Q:0<q)(R0:0<r):HasDerivAt (phi p q) (dphi p q r) r:=by
  unfold phi dphi
  convert (((hasDerivAt_id' r).const_mul p).sub ((hasDerivAt_const r q).div (hasDerivAt_id' r) R0.ne')).div_const (p+q) using 1
  simp;ring
theorem dphi_pos(p q r:ℝ)(P:0<p)(Q:0<q)(R0:0<r):0<dphi p q r:=by unfold dphi;positivity

theorem phi_inv_pos(p q u:ℝ)(P:0<p)(Q:0<q):0<phiInv p q u:=by
  have E:|(p+q)*u|<sqrt ((p+q)^2*u^2+4*p*q):=by
    apply (Real.lt_sqrt (abs_nonneg _)).2
    rw [sq_abs,mul_pow]
    nlinarith [mul_pos P Q]
  unfold phiInv
  apply div_pos _ (by positivity)
  linarith [neg_abs_le ((p+q)*u)]
theorem phi_inv_quad(p q u:ℝ)(P:0<p)(Q:0<q):
    p*phiInv p q u^2-(p+q)*u*phiInv p q u-q=0:=by
  let z:=sqrt ((p+q)^2*u^2+4*p*q)
  change p*(((p+q)*u+z)/(2*p))^2-(p+q)*u*(((p+q)*u+z)/(2*p))-q=0
  have Z:z^2=(p+q)^2*u^2+4*p*q:=sq_sqrt (by positivity)
  field_simp [P.ne']
  linear_combination Z
theorem phi_right_inverse(p q u:ℝ)(P:0<p)(Q:0<q):
    phi p q (phiInv p q u)=u:=by
  have A:=phi_inv_quad p q u P Q
  have B:=phi_inv_pos p q u P Q
  unfold phi
  field_simp [B.ne',show (p+q)≠0 by positivity]
  linear_combination A
theorem phi_inj(p q:ℝ)(P:0<p)(Q:0<q):InjOn (phi p q) (Ioi (0:ℝ)):=by
  intro r R0 t T0 E
  have A:0<r:=R0
  have B:0<t:=T0
  unfold phi at E
  have E':p*r-q/r=p*t-q/t:=(div_left_inj' (show (p+q)≠0 by positivity)).mp E
  field_simp [A.ne',B.ne'] at E'
  have H:(r-t)*(p*r*t+q)=0:=by linear_combination E'
  exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right (by positivity))
theorem phi_image(p q:ℝ)(P:0<p)(Q:0<q):phi p q '' Ioi (0:ℝ)=univ:=by
  apply subset_antisymm (subset_univ _)
  intro u U
  exact ⟨phiInv p q u,phi_inv_pos p q u P Q,phi_right_inverse p q u P Q⟩
theorem mirror_pos(p q r:ℝ)(P:0<p)(Q:0<q)(R0:0<r):0<mirror p q r:=by unfold mirror;positivity
theorem mirror_invol(p q r:ℝ)(P:0<p)(Q:0<q)(R0:0<r):mirror p q (mirror p q r)=r:=by
  unfold mirror;field_simp [P.ne',Q.ne',R0.ne'] <;>ring
theorem mirror_inj(p q:ℝ)(P:0<p)(Q:0<q):InjOn (mirror p q) (Ioi (0:ℝ)):=by
  intro x X0 y Y0 E
  have H:=congrArg (mirror p q) E
  rwa [mirror_invol p q x P Q X0,mirror_invol p q y P Q Y0] at H
theorem mirror_image(p q:ℝ)(P:0<p)(Q:0<q):
    mirror p q '' Ioi (0:ℝ)=Ioi (0:ℝ):=by
  apply subset_antisymm
  · rintro r ⟨t,T,E⟩;subst r;exact mirror_pos p q t P Q T
  · intro r R0;exact ⟨mirror p q r,mirror_pos p q r P Q R0,mirror_invol p q r P Q R0⟩
theorem mirror_D(p q r:ℝ)(P:0<p)(Q:0<q)(R0:0<r):
    HasDerivAt (mirror p q) (-mJac p q r) r:=by
  unfold mirror mJac
  convert (hasDerivAt_const r q).div ((hasDerivAt_id' r).const_mul p) (by positivity) using 1
  field_simp [P.ne',R0.ne'] <;>ring
theorem mirror_phi(p q r:ℝ)(P:0<p)(Q:0<q)(R0:0<r):phi p q (mirror p q r)= -phi p q r:=by
  unfold phi mirror;field_simp [P.ne',Q.ne',R0.ne',show p+q≠0 by positivity] <;>ring
theorem mirrorJac_pos(p q r:ℝ)(P:0<p)(Q:0<q)(R0:0<r):0<mJac p q r:=by unfold mJac;positivity

theorem den_phi(p q r:ℝ)(P:0<p)(Q:0<q)(R0:0<r):
    den (phi p q r)=(1+r^2)*(p^2*r^2+q^2)/((p+q)^2*r^2):=by
  unfold den phi;field_simp [R0.ne',show p+q≠0 by positivity] <;>ring
theorem mirror_den(p q r:ℝ)(P:0<p)(Q:0<q)(R0:0<r):
    1+(mirror p q r)^2=(p^2*r^2+q^2)/(p^2*r^2):=by
  unfold mirror;field_simp [P.ne',R0.ne'] <;>ring

theorem independent_row_identity(p q r:ℝ)(P:0<p)(Q:0<q)(R0:0<r):
    R (a p q) (phi p q r)*dphi p q r=B₂ (r^2)+mJac p q r*B₂ ((mirror p q r)^2):=by
  unfold R
  rw [den_phi p q r P Q R0]
  unfold a phi dphi B₂ mJac
  rw [mirror_den p q r P Q R0]
  unfold mirror
  field_simp [P.ne',Q.ne',R0.ne',show (p+q)≠0 by positivity,show p^2*r^2+q^2≠0 by positivity,
    show 1+r^2≠0 by positivity] <;>ring
#print axioms phi_right_inverse
#print axioms independent_row_identity
end AdS5CFT4.Localization.RectangleBorel
