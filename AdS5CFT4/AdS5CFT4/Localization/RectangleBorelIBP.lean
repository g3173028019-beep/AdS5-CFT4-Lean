import AdS5CFT4.Localization.RectangleGaussianRat
/-! # True Borel density by Gaussian integration by parts
The original scaled Gaussian density has terms linear/quadratic
in X. An actual signed primitive eliminates BOTH coefficients.
No contour or lattice identity is used to obtain the rational
density R(a,u).
-/
noncomputable section
open Real Polynomial Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.RectangleBorel
open InstantonRectangle
def h1(a u:ℝ):ℝ:=2*u^3*((8*a-3)*u^2+3-16*a)/(den u)^4
def h2(a u:ℝ):ℝ:= -4*a*u^3*(16*a+u^2-3)/(den u)^3
def h3(a u:ℝ):ℝ:=2*a*u*(48*a*u^2-48*a+u^4-14*u^2+9)/(den u)^4
def d1(a u:ℝ):ℝ:= -3*u^2*(8*a*u^4-40*a*u^2+16*a-3*u^4+10*u^2-3)/(den u)^5
def R(a u:ℝ):ℝ:=
  ((9-27*a)*u^6+(-240*a^2+195*a-30)*u^4+(480*a^2-153*a+9)*u^2-48*a^2+9*a)/(den u)^5

theorem den_pos(u:ℝ):0 < den u:=by unfold den;positivity
theorem g1_h(a u:ℝ):g1 a u=u*h1 a u:=by unfold g1 h1;ring
theorem g2_h(a u:ℝ):g2 a u=u*h2 a u:=by unfold g2 h2;ring

theorem den_D(u:ℝ):HasDerivAt den (2*u) u:=by
  unfold den;convert ((hasDerivAt_id' u).pow 2).const_add 1 using 1;simp
theorem e_D(x u:ℝ):HasDerivAt (e x) (-2*x*u*e x u) u:=by
  unfold e;convert (((hasDerivAt_id' u).pow 2).const_mul (-x)).exp using 1;simp;ring

theorem h1_D(a u:ℝ):HasDerivAt (h1 a) (2*d1 a u) u:=by
  let D:=hasDerivAt_id' u
  apply (((D.pow 3).const_mul 2).fun_mul ((((D.pow 2).const_mul (8*a-3)).add_const 3).sub_const (16*a))).fun_div
    ((den_D u).pow 4) (pow_ne_zero _ (den_pos u).ne') |>.congr_deriv
  unfold d1
  simp only [Pi.pow_apply,Pi.add_apply,Pi.sub_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  field_simp [(den_pos u).ne'];unfold den;ring
theorem h2_D(a u:ℝ):HasDerivAt (h2 a) (2*u*h3 a u) u:=by
  let D:=hasDerivAt_id' u
  apply (((D.pow 3).const_mul (-4*a)).fun_mul (((D.pow 2).const_add (16*a)).sub_const 3)).fun_div
    ((den_D u).pow 3) (pow_ne_zero _ (den_pos u).ne') |>.congr_deriv
  unfold h3
  simp only [Pi.pow_apply,Pi.add_apply,Pi.sub_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  field_simp [(den_pos u).ne'];unfold den;ring
theorem h3_D(a u:ℝ):HasDerivAt (h3 a) (2*(R a u-d1 a u)) u:=by
  let D:=hasDerivAt_id' u
  have A:=((((((D.pow 2).const_mul (48*a)).sub_const (48*a)).add (D.pow 4)).sub ((D.pow 2).const_mul 14)).add_const 9)
  apply ((D.const_mul (2*a)).fun_mul A).fun_div
    ((den_D u).pow 4) (pow_ne_zero _ (den_pos u).ne') |>.congr_deriv
  unfold R d1
  simp only [Pi.pow_apply,Pi.sub_apply,Pi.add_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  field_simp [(den_pos u).ne'];unfold den;ring

def hPr(a x u:ℝ):ℝ:= e x u*(h1 a u+x*h2 a u+h3 a u)/2
theorem hPr_D(a x u:ℝ):HasDerivAt (hPr a x) (e x u*(R a u-(x*g1 a u+x^2*g2 a u))) u:=by
  unfold hPr
  apply (((e_D x u).fun_mul (((h1_D a u).add ((h2_D a u).const_mul x)).add (h3_D a u))).div_const 2).congr_deriv
  rw [g1_h,g2_h];simp only [Pi.add_apply];ring

def hP1(a:ℝ):Polynomial ℝ:= C 2*Polynomial.X^3*(C (8*a-3)*Polynomial.X^2+C (3-16*a))
def hP2(a:ℝ):Polynomial ℝ:= C (-4*a)*Polynomial.X^3*(C (16*a-3)+Polynomial.X^2)
def hP3(a:ℝ):Polynomial ℝ:= C (2*a)*Polynomial.X*(C (48*a-14)*Polynomial.X^2+Polynomial.X^4+C (9-48*a))
def RP(a:ℝ):Polynomial ℝ:= C (9-27*a)*Polynomial.X^6+C (-240*a^2+195*a-30)*Polynomial.X^4+
  C (480*a^2-153*a+9)*Polynomial.X^2+C (-48*a^2+9*a)
theorem h1_rat(a u:ℝ):h1 a u=rat (hP1 a) 4 u:=by unfold h1 rat hP1;simp;ring
theorem h2_rat(a u:ℝ):h2 a u=rat (hP2 a) 3 u:=by unfold h2 rat hP2;simp;ring
theorem h3_rat(a u:ℝ):h3 a u=rat (hP3 a) 4 u:=by unfold h3 rat hP3;simp;ring
theorem R_rat(a u:ℝ):R a u=rat (RP a) 5 u:=by unfold R rat RP;simp;ring

theorem R_int(a:ℝ){x:ℝ}(X0:0 < x):Integrable (fun u:ℝ↦e x u*R a u):=by
  simp_rw [R_rat]; exact erat_int (RP a) 5 X0
theorem g1_int(a:ℝ){x:ℝ}(X0:0 < x):Integrable (fun u:ℝ↦e x u*g1 a u):=by
  have H:=erat_int (Polynomial.X*hP1 a) 4 X0
  apply H.congr;filter_upwards with u
  rw [g1_h,h1_rat];unfold rat;simp only [eval_mul,eval_X];ring
theorem g2_int(a:ℝ){x:ℝ}(X0:0 < x):Integrable (fun u:ℝ↦e x u*g2 a u):=by
  have H:=erat_int (Polynomial.X*hP2 a) 3 X0
  apply H.congr;filter_upwards with u
  rw [g2_h,h2_rat];unfold rat;simp only [eval_mul,eval_X];ring
theorem raw_int(a:ℝ){x:ℝ}(X0:0 < x):Integrable (fun u:ℝ↦e x u*(x*g1 a u+x^2*g2 a u)):=by
  have H:=((g1_int a X0).const_mul x).add ((g2_int a X0).const_mul (x^2))
  apply H.congr;filter_upwards with u;simp only [Pi.add_apply,Pi.sub_apply];ring
theorem hPr_lim(a:ℝ){x:ℝ}(X0:0 < x):Tendsto (hPr a x) (cocompact ℝ) (𝓝 0):=by
  have A:=erat_decay (hP1 a) 4 X0
  have B:=erat_decay (hP2 a) 3 X0
  have C:=erat_decay (hP3 a) 4 X0
  have H:=((A.add (B.const_mul x)).add C).div_const 2
  convert H using 1
  · funext u;unfold hPr;rw [h1_rat,h2_rat,h3_rat];ring
  · simp
#print axioms hPr_D
#print axioms hPr_lim
#print axioms R_int
end AdS5CFT4.Localization.RectangleBorel
