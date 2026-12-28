import Mathlib
noncomputable section
namespace AdS5CFT4.Moduli.D3InternalSplit
open Real Filter Set MeasureTheory
open scoped Topology Interval

def del (d r:ℝ):ℝ:=r^2+d^2
def den (r c v t:ℝ):ℝ:=r^2+(v*t-c)^2
lemma denp {r:ℝ}(hr:0<r)(c v t:ℝ):0<den r c v t:=by unfold den;positivity
lemma delp {r:ℝ}(hr:0<r)(d:ℝ):0<del d r:=by unfold del;positivity
def branch (r c v t:ℝ):ℝ:=1/(den r c v t)^2
def branch1 (r c v t:ℝ):ℝ:= -4*v*(v*t-c)/(den r c v t)^3
def branch2 (r c v t:ℝ):ℝ:= -4*v^2/(den r c v t)^3+24*v^2*(v*t-c)^2/(den r c v t)^4
lemma affinejet(v c t:ℝ):HasDerivAt (fun t:ℝ=>v*t-c) v t:=by simpa using ((hasDerivAt_id t).const_mul v).sub_const c
lemma denjet(r c v t:ℝ):HasDerivAt (den r c v) (2*(v*t-c)*v) t:=by
  convert (hasDerivAt_const t (r^2)).add ((affinejet v c t).pow 2) using 1 <;> first | rfl | ring
lemma brjet {r:ℝ}(hr:0<r)(c v t:ℝ):HasDerivAt (branch r c v) (branch1 r c v t) t:=by
  have hp:=denp hr c v t
  apply ((hasDerivAt_const t (1:ℝ)).div ((denjet r c v t).pow 2) (pow_ne_zero 2 hp.ne')).congr_deriv
  unfold branch1;simp only [Pi.pow_apply];field_simp [hp.ne'];ring
lemma brjet2 {r:ℝ}(hr:0<r)(c v t:ℝ):HasDerivAt (branch1 r c v) (branch2 r c v t) t:=by
  have hp:=denp hr c v t
  apply (((affinejet v c t).const_mul (-4*v)).div ((denjet r c v t).pow 3) (pow_ne_zero 3 hp.ne')).congr_deriv
  unfold branch2;simp only [Pi.pow_apply];field_simp [hp.ne'];ring

def H(Q d r v t:ℝ):ℝ:=Q*(branch r d v t+branch r (-d) v t)
def H1(Q d r v t:ℝ):ℝ:=Q*(branch1 r d v t+branch1 r (-d) v t)
def H2(Q d r v t:ℝ):ℝ:=Q*(branch2 r d v t+branch2 r (-d) v t)
lemma Hp {Q r:ℝ}(hq:0<Q)(hr:0<r)(d v t:ℝ):0<H Q d r v t:=by
  unfold H branch
  exact mul_pos hq (add_pos (one_div_pos.mpr (pow_pos (denp hr d v t) 2)) (one_div_pos.mpr (pow_pos (denp hr (-d) v t) 2)))
theorem Hjet {r:ℝ}(hr:0<r)(Q d v t:ℝ):HasDerivAt (H Q d r v) (H1 Q d r v t) t:=
  ((brjet hr d v t).add (brjet hr (-d) v t)).const_mul Q
theorem Hjet2 {r:ℝ}(hr:0<r)(Q d v t:ℝ):HasDerivAt (H1 Q d r v) (H2 Q d r v t) t:=
  ((brjet2 hr d v t).add (brjet2 hr (-d) v t)).const_mul Q
theorem actual_Hzero {r:ℝ}(hr:0<r)(Q d v:ℝ):
    H Q d r v 0=2*Q/(del d r)^2 ∧ H1 Q d r v 0=0 ∧
    H2 Q d r v 0=8*Q*v^2*(5*d^2-r^2)/(del d r)^4:=by
  have hh:=delp hr d
  have hden:∀c:ℝ,den r c v 0=r^2+c^2:=by intro c;unfold den;ring
  have hp:den r d v 0=del d r:=by rw [hden];rfl
  have hm:den r (-d) v 0=del d r:=by rw [hden];unfold del;ring
  simp only [H,H1,H2,branch,branch1,branch2,hp,hm,mul_zero,zero_sub,neg_neg]
  refine ⟨?_,?_,?_⟩ <;> field_simp [hh.ne'] <;> (try simp only [del]) <;> ring
theorem actual_original_det {h:ℝ}(hp:0<h)(r p:ℝ):
    ((sqrt h)⁻¹)^3*(sqrt h)^5*r^8*(1+p^2)=h*r^8*(1+p^2):=by
  have hs:=Real.sqrt_pos.2 hp
  have he:=Real.sq_sqrt hp.le
  calc
   _ = (sqrt h)^2*r^8*(1+p^2) := by field_simp [hs.ne'] <;>ring
   _ = _ := by rw [he]

def W(Q d r v p t:ℝ):ℝ:=H Q d r v t*(1+t^2*p^2)
def W1(Q d r v p t:ℝ):ℝ:=H1 Q d r v t*(1+t^2*p^2)+2*t*p^2*H Q d r v t
def area(Q d r v p t:ℝ):ℝ:=r^4*sqrt (W Q d r v p t)
def area1(Q d r v p t:ℝ):ℝ:=r^4*(W1 Q d r v p t/(2*sqrt (W Q d r v p t)))
lemma Wp {Q r:ℝ}(hq:0<Q)(hr:0<r)(d v p t:ℝ):0<W Q d r v p t:=by unfold W;exact mul_pos (Hp hq hr d v t) (by positivity)
lemma polyJet(p t:ℝ):HasDerivAt (fun t:ℝ=>1+t^2*p^2) (2*t*p^2) t:=by
  convert (hasDerivAt_const t (1:ℝ)).add ((hasDerivAt_pow 2 t).mul_const (p^2)) using 1 <;> first | rfl | ring
lemma Wjet {r:ℝ}(hr:0<r)(Q d v p t:ℝ):HasDerivAt (W Q d r v p) (W1 Q d r v p t) t:=by
  apply ((Hjet hr Q d v t).mul (polyJet p t)).congr_deriv
  unfold W1;ring
lemma W1jet0 {r:ℝ}(hr:0<r)(Q d v p:ℝ):
    HasDerivAt (W1 Q d r v p) (H2 Q d r v 0+2*p^2*H Q d r v 0) 0:=by
  have ja:HasDerivAt (fun t:ℝ=>2*t*p^2) (2*p^2) 0:=by simpa using (((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const (p^2))
  apply (((Hjet2 hr Q d v 0).mul (polyJet p 0)).add (ja.mul (Hjet hr Q d v 0))).congr_deriv
  simp <;>ring
theorem actual_area_jet {Q r:ℝ}(hq:0<Q)(hr:0<r)(d v p t:ℝ):HasDerivAt (area Q d r v p) (area1 Q d r v p t) t:=
  ((Wjet hr Q d v p t).sqrt (Wp hq hr d v p t).ne').const_mul (r^4)
def weight(d r:ℝ):ℝ:=r^4/del d r
def V(d r:ℝ):ℝ:=2*(5*d^2-r^2)/(del d r)^2
theorem actual_area_hessian {Q r:ℝ}(hq:0<Q)(hr:0<r)(d v p:ℝ):
    area1 Q d r v p 0=0 ∧ HasDerivAt (area1 Q d r v p) (sqrt (2*Q)*weight d r*(p^2+V d r*v^2)) 0:=by
  have hp:=delp hr d
  have hz:=actual_Hzero hr Q d v
  have w0:W Q d r v p 0=2*Q/(del d r)^2:=by simp [W,hz.1]
  have w1z:W1 Q d r v p 0=0:=by simp [W1,hz.2.1]
  have sq:sqrt (W Q d r v p 0)=sqrt (2*Q)/del d r:=by rw [w0,Real.sqrt_div (by positivity),Real.sqrt_sq hp.le]
  refine ⟨by simp [area1,w1z],?_⟩
  have jden:=((Wjet hr Q d v p 0).sqrt (Wp hq hr d v p 0).ne').const_mul (2:ℝ)
  have hn:2*sqrt (W Q d r v p 0)≠0:=ne_of_gt (by positivity [Wp hq hr d v p 0])
  apply (((W1jet0 hr Q d v p).div jden hn).const_mul (r^4)).congr_deriv
  rw [w1z,hz.1,hz.2.2,sq]
  have hsq:sqrt (2*Q)≠0:=ne_of_gt (Real.sqrt_pos.2 (by positivity))
  have hs: (sqrt (2*Q))^2=2*Q:=Real.sq_sqrt (by positivity)
  simp only [zero_mul,sub_zero]
  have hfac : 2*Q/sqrt (2*Q)=sqrt (2*Q) := (div_eq_iff hsq).2 (by simpa [pow_two] using hs.symm)
  calc
   _ = (2*Q/sqrt (2*Q))*weight d r*(p^2+V d r*v^2) := by unfold weight V; field_simp [hp.ne',hsq] <;> ring
   _=_:=by rw [hfac]

def weight1(d r:ℝ):ℝ:=4*r^3/del d r-2*r^5/(del d r)^2
lemma weight_jet {r:ℝ}(hr:0<r)(d:ℝ):HasDerivAt (weight d) (weight1 d r) r:=by
  have j:HasDerivAt (del d) (2*r) r:=by
    convert (hasDerivAt_pow 2 r).add_const (d^2) using 1 <;> first | rfl | ring
  apply ((hasDerivAt_pow 4 r).div j (delp hr d).ne').congr_deriv
  unfold weight1;field_simp [(delp hr d).ne'];ring

def jacobi (d r y p q:ℝ):ℝ:=del d r^2*r*q+2*del d r*(d^2+del d r)*p+2*r*(r^2-5*d^2)*y
def alternateExpression (d r y p q:ℝ):ℝ:=del d r^2*r*q+del d r*(d^2+del d r)*p+2*r*(r^2-5*d^2)*y
theorem actual_jacobi {r:ℝ}(hr:0<r)(d y p q:ℝ):
    (del d r)^3/r^3*(weight d r*q+weight1 d r*p-weight d r*V d r*y)=jacobi d r y p q:=by
  unfold weight weight1 V jacobi
  field_simp [hr.ne',(delp hr d).ne'];unfold del;ring
theorem equation_audit {r:ℝ}(hr:0<r)(d y p q:ℝ):
    jacobi d r y p q-alternateExpression d r y p q=del d r*(d^2+del d r)*p ∧
    (jacobi d r y p q=alternateExpression d r y p q↔p=0):=by
  have hp:=delp hr d
  have hh:0<del d r*(d^2+del d r):=by positivity
  have eq:jacobi d r y p q-alternateExpression d r y p q=del d r*(d^2+del d r)*p:=by unfold jacobi alternateExpression;ring
  refine ⟨eq,?_⟩
  rw [←sub_eq_zero,eq,mul_eq_zero]
  simp [hh.ne']
theorem indicial (d g:ℝ):
    del d 0^2*g*(g-1)+2*del d 0*(d^2+del d 0)*g=d^4*g*(g+3) ∧
    del d 0^2*g*(g-1)+del d 0*(d^2+del d 0)*g=d^4*g*(g+1):=by unfold del;constructor <;> ring
theorem UV_indicial (g:ℂ):g*(g-1)+2*g+2=g^2+g+2 ∧ g*(g-1)+g+2=g^2+2:=by constructor <;> ring
theorem normal_form(s z p:ℝ):
    (p+(s-3/2)*z)^2+2*s*(5-6*s)*z^2 =
      p^2+(9/4+5*s-9*s^2)*z^2+(2*s*(1-s)*z^2+2*(s-3/2)*z*p):=by ring
theorem high_radius_negative(s:ℝ)(hs : 19/20 ≤ s)(h1 : s ≤ 1):9/4+5*s-9*s^2≤ -1:=by
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0≤9*s+71/20 by linarith)]
def bump(x:ℝ):ℝ:=x^2*(4-x)^2
def bump1(x:ℝ):ℝ:=2*x*(4-x)*(4-2*x)
def primitive(x:ℝ):ℝ:= -x^9/9+2*x^8-80*x^7/7+32*x^6/3+576*x^5/5-384*x^4+1024*x^3/3
lemma bumpJet(x:ℝ):HasDerivAt bump (bump1 x) x:=by
  have j:HasDerivAt (fun x:ℝ=>4-x) (-1) x:=by
    convert (hasDerivAt_const x (4:ℝ)).sub (hasDerivAt_id x) using 1 <;> first | rfl | (funext t;rfl) | ring
  apply ((hasDerivAt_pow 2 x).mul (j.pow 2)).congr_deriv
  unfold bump1;simp only [Pi.pow_apply];ring
theorem actual_compact_trial : (∫x in (0:ℝ)..4,bump1 x^2-bump x^2)= -(4:ℝ)^9/2520:=by
  have j:∀x:ℝ,HasDerivAt primitive (bump1 x^2-bump x^2) x:=by
    intro x
    unfold primitive
    apply (((((((((hasDerivAt_pow 9 x).neg).div_const 9).add ((hasDerivAt_pow 8 x).const_mul 2)).sub (((hasDerivAt_pow 7 x).const_mul 80).div_const 7)).add (((hasDerivAt_pow 6 x).const_mul 32).div_const 3)).add (((hasDerivAt_pow 5 x).const_mul 576).div_const 5)).sub ((hasDerivAt_pow 4 x).const_mul 384)).add (((hasDerivAt_pow 3 x).const_mul 1024).div_const 3)).congr_deriv
    unfold bump1 bump;ring
  have hc:Continuous (fun x=>bump1 x^2-bump x^2):=by unfold bump1 bump;fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>j x) (hc.intervalIntegrable _ _)]
  norm_num [primitive]
#print axioms actual_area_hessian
#print axioms actual_jacobi
#print axioms equation_audit
#print axioms actual_compact_trial
end AdS5CFT4.Moduli.D3InternalSplit
