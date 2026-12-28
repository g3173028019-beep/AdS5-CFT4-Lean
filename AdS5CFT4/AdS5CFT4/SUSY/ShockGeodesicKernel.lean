import AdS5CFT4.SUSY.TransverseShockGreen
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # From the invariant chordal coordinate to the actual upper-half-space H³ PDE
Unit-radius hyperbolic metric ds²=(dx²+dy²+dz²)/z². The source is at
(0,0,1), q=cosh(distance)=1+((z−1)²+x²+y²)/(2z). The scalar kernel
and its first two derivatives are computed on q>1. This independently
relates the radial unit-source solution to the cartesian shock equation. -/
open Real
noncomputable section
namespace AdS5CFT4.SUSY.ShockH3
def chord (x y z:ℝ):=(z^2+x^2+y^2+1)/(2*z)
def qz (x y z:ℝ):=(z^2-x^2-y^2-1)/(2*z^2)
def qzz (x y z:ℝ):=(x^2+y^2+1)/z^3

theorem distance_identity {z:ℝ}(n:0<z)(x y:ℝ):
    chord x y z-1=((z-1)^2+x^2+y^2)/(2*z):=by unfold chord;field_simp [n.ne'];ring

theorem coordinates {z:ℝ}(n:0<z)(x y:ℝ):
    z^2*((x/z)^2+(y/z)^2+(qz x y z)^2)=(chord x y z)^2-1 ∧
    z^2*(1/z+1/z+qzz x y z)-z*qz x y z=3*chord x y z:=by
  unfold qz qzz chord;constructor <;>field_simp [n.ne'] <;>ring

theorem dx {z:ℝ}(n:0<z)(x y:ℝ):HasDerivAt (fun t↦chord t y z) (x/z) x:=by
  unfold chord;convert ((((hasDerivAt_id x).pow 2).const_add (z^2) |>.add_const (y^2) |>.add_const 1).div_const (2*z)) using 1 <;>simp <;>ring

theorem dz {z:ℝ}(n:0<z)(x y:ℝ):HasDerivAt (chord x y) (qz x y z) z ∧
    HasDerivAt (qz x y) (qzz x y z) z:=by
  have h1:HasDerivAt (fun s:ℝ↦s^2+x^2+y^2+1) (2*z) z:=by
    simpa using ((((hasDerivAt_id z).pow 2).add_const (x^2)).add_const (y^2)).add_const 1
  have h2:HasDerivAt (fun s:ℝ↦s^2-x^2-y^2-1) (2*z) z:=by
    simpa using ((((hasDerivAt_id z).pow 2).sub_const (x^2)).sub_const (y^2)).sub_const 1
  have v1:HasDerivAt (fun s:ℝ↦2*s) 2 z:=by simpa using (hasDerivAt_id z).const_mul 2
  have v2:HasDerivAt (fun s:ℝ↦2*s^2) (4*z) z:=by
    convert ((hasDerivAt_id z).pow 2).const_mul 2 using 1 <;>simp <;>ring
  constructor
  · apply (h1.fun_div v1 (show 2*z≠0 by positivity)).congr_deriv
    unfold qz;field_simp [n.ne'] <;>ring
  · apply (h2.fun_div v2 (show 2*z^2≠0 by positivity)).congr_deriv
    unfold qzz;field_simp [n.ne'] <;>ring

def S (q:ℝ):=sqrt (q^2-1)
def radialQ (q:ℝ):=((2*q^2-1)/S q-2*q)/(4*π)
def dQ (q:ℝ):=((2*q^3-3*q)/(S q)^3-2)/(4*π)
def ddQ (q:ℝ):=3/(4*π*(S q)^5)

theorem root_sq {q:ℝ}(p:1<q):S q^2=q^2-1:=sq_sqrt (by nlinarith)
theorem root_pos {q:ℝ}(p:1<q):0<S q:=sqrt_pos.mpr (by nlinarith)
theorem droot {q:ℝ}(p:1<q):HasDerivAt S (q/S q) q:=by
  have h:HasDerivAt (fun x:ℝ↦x^2-1) (2*q) q:=by simpa using ((hasDerivAt_id q).pow 2).sub_const 1
  apply (h.sqrt (by nlinarith : q^2-1≠0)).congr_deriv
  unfold S;field_simp [(root_pos p).ne'] <;>ring

theorem radial_eq {r:ℝ}(p:0<r):radialQ (cosh r)=green r:=by
  have s:sqrt (cosh r^2-1)=sinh r:=by rw [←Real.sinh_sq,Real.sqrt_sq (sinh_pos_iff.mpr p).le]
  have d:decay r=(cosh r-sinh r)^2:=by unfold decay;rw [Real.cosh_eq,Real.sinh_eq,show -2*r= -r+-r by ring,Real.exp_add];ring
  unfold radialQ green S;rw [s,d]
  field_simp [pi_ne_zero,(sinh_pos_iff.mpr p).ne']
  linear_combination (cosh_sq_sub_sinh_sq r)

theorem derivatives {q:ℝ}(p:1<q):HasDerivAt radialQ (dQ q) q ∧ HasDerivAt dQ (ddQ q) q:=by
  let w:=S q
  have R:w^2=q^2-1:=root_sq p
  have wn:w≠0:=(root_pos p).ne'
  have a:HasDerivAt (fun x:ℝ↦2*x^2-1) (4*q) q:=by
    convert (((hasDerivAt_id q).pow 2).const_mul 2).sub_const 1 using 1 <;>simp <;>ring
  have b:HasDerivAt (fun x:ℝ↦2*x^3-3*x) (6*q^2-3) q:=by
    apply (((((hasDerivAt_id q).pow 3).const_mul 2).fun_sub ((hasDerivAt_id q).const_mul 3))).congr_deriv
    simp;ring
  have k:HasDerivAt (fun x:ℝ↦2*x) 2 q:=by simpa using (hasDerivAt_id q).const_mul 2
  have v:HasDerivAt (fun x↦(S x)^3) (3*q*w) q:=by
    apply ((droot p).pow 3).congr_deriv
    change (3:ℝ)*w^(3-1)*(q/w)=3*q*w
    field_simp [wn] <;>ring
  have A:(4*q*w-(2*q^2-1)*(q/w))/w^2=(2*q^3-3*q)/w^3:=by
    field_simp [wn];linear_combination 4*R
  have B:(6*q^2-3)*w^2-(2*q^3-3*q)*(3*q)=3:=by rw [R];ring
  have E:((6*q^2-3)*w^3-(2*q^3-3*q)*(3*q*w))/(w^3)^2=3/w^5:=by
    rw [show (6*q^2-3)*w^3-(2*q^3-3*q)*(3*q*w)=w*((6*q^2-3)*w^2-(2*q^3-3*q)*(3*q)) by ring,B]
    field_simp [wn] <;>ring
  constructor
  · apply ((((a.fun_div (droot p) wn).sub k).div_const (4*π))).congr_deriv
    change ((4*q*w-(2*q^2-1)*(q/w))/w^2-2)/(4*π)=_
    rw [A];rfl
  · apply ((((b.fun_div v (pow_ne_zero 3 wn)).sub_const 2).div_const (4*π))).congr_deriv
    change (((6*q^2-3)*w^3-(2*q^3-3*q)*(3*q*w))/(w^3)^2)/(4*π)=3/(4*π*w^5)
    rw [E];ring

theorem ode {q:ℝ}(p:1<q):(q^2-1)*ddQ q+3*q*dQ q=3*radialQ q:=by
  have R:=root_sq p;unfold radialQ dQ ddQ
  field_simp [pi_ne_zero,(root_pos p).ne']
  ring_nf at *
  grind

/-- Unreduced 3d Laplacian with the second-order chain rule at all
three Cartesian coordinates. No selected ray or angular sampling. -/
theorem actual {z:ℝ}(n:0<z)(x y:ℝ)(p:1<chord x y z):
    let q:=chord x y z
    z^2*(ddQ q*(x/z)^2+dQ q/z+(ddQ q*(y/z)^2+dQ q/z)+
      (ddQ q*(qz x y z)^2+dQ q*qzz x y z))-z*(dQ q*qz x y z)=3*radialQ q:=by
  dsimp only;obtain ⟨E,D⟩:=coordinates n x y;have O:=ode p
  linear_combination ddQ (chord x y z)*E+dQ (chord x y z)*D+O

#print axioms derivatives
#print axioms radial_eq
#print axioms actual
end AdS5CFT4.SUSY.ShockH3
