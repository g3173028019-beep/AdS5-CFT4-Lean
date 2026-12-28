import AdS5CFT4.Moduli.SO5ChiralLiftHodge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-! SO(5) critical T=diag(3a,a,...,a), L(gauge)=1. The BHS 1506.01385
Eq(5.26) dressed twoform ω=f dθ∧u+g v+i h w where u=i_n A,
v=A|S4,w=i_n(*5 A) and A is a constant real twoform of R5 (ten
complex chiral coefficients after complexification). Standard actual
sphere exterior identities du=2v,dv=0,dw=3*4u,d*4u=0, and original
linear IIB d(*10 G)=i F5∧G at fixed τ, electric F5=-6a² volE, are
explicit geometric inputs. Actual product Hodge in previous leaf gives
the coclosed (4,4) row and all three independent (5,3) real rows below.
One retained linear complex chiral representation, not full SO5 stability. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.Moduli.SO5ChiralFieldEquation
open SO5ChiralLiftHodge
lemma bpos:0<sqrt (3:ℝ):=sqrt_pos.2 (by norm_num)
lemma bb:sqrt (3:ℝ)*sqrt 3=3:=by nlinarith only [sq_sqrt (by norm_num:0≤(3:ℝ))]
lemma Djet(t:ℝ):HasDerivAt D (-4*sin t*cos t) t:=by
 convert (((hasDerivAt_cos t).fun_pow 2).const_mul 2).const_add 1 using 1
 · funext x;unfold D;ring
 · ring
def gp(t:ℝ):ℝ:= -(sin t)^3*(5-2*(cos t)^2)/(sqrt 3*(D t)^2)
def hp(t:ℝ):ℝ:= -(sin t)^2*cos t*(7+2*(cos t)^2)/(D t)^2
lemma actual_gjet(t:ℝ):HasDerivAt g (2*f t+gp t) t:=by
 have H:=((((hasDerivAt_sin t).fun_pow 2).mul (hasDerivAt_cos t)).const_mul (sqrt 3)).div (Djet t) (D_pos t).ne'
 have N:3*((2*sin t*(cos t)^2-(sin t)^3)*D t+4*(sin t)^3*(cos t)^2)= 2*sin t*(D t)^2-(sin t)^3*(5-2*(cos t)^2):=by
  unfold D
  linear_combination 2*sin t*(1+2*(cos t)^2)*(sin_sq_add_cos_sq t)
 rw [show g=(fun x=>sqrt 3*((sin x)^2*cos x)/D x) by funext x;unfold g;ring]
 apply H.congr_deriv
 calc
  _ = sqrt 3*((2*sin t*(cos t)^2-(sin t)^3)*D t+4*(sin t)^3*(cos t)^2)/(D t)^2 := by simp only [Pi.mul_apply] <;> ring
  _ = (sqrt 3*sqrt 3)*((2*sin t*(cos t)^2-(sin t)^3)*D t+4*(sin t)^3*(cos t)^2)/(sqrt 3*(D t)^2):=by field_simp [bpos.ne', (D_pos t).ne'] <;> ring
  _ = 2*f t+gp t:=by rw [bb,N];unfold f gp;field_simp [bpos.ne',(D_pos t).ne'] <;> ring
lemma actual_hjet(t:ℝ):HasDerivAt h (hp t) t:=by
 have H:=(((hasDerivAt_sin t).fun_pow 3).neg).div (Djet t) (D_pos t).ne'
 have E:3*D t+4*(sin t)^2=7+2*(cos t)^2:=by unfold D;nlinarith only [sin_sq_add_cos_sq t]
 apply H.congr_deriv
 calc
  _ = -(sin t)^2*cos t*(3*D t+4*(sin t)^2)/(D t)^2:=by simp only [Pi.neg_apply] <;> ring
  _ = hp t:=by rw [E];rfl
def A0(t:ℝ):ℝ:=sin t^3
def Cg(t:ℝ):ℝ:=(sin t)^2*cos t
def Ch(t:ℝ):ℝ:= -(sin t)^3/sqrt 3
def P(a t:ℝ):ℝ:=a^2*(5-2*(cos t)^2)*h t
def Q(a t:ℝ):ℝ:= -sqrt 3*a^2*(sin t)^2*cos t*(7+2*(cos t)^2)/D t
def R(a t:ℝ):ℝ:= -sqrt 3*a^2*D t*sin t
def qd(a t:ℝ):ℝ:=sqrt 3*a^2*sin t*(7-29*(cos t)^2-20*(cos t)^4-12*(cos t)^6)/(D t)^2
theorem actual_weighted (a t:ℝ)(ha:0<a)(hs:0<sin t):
 wA a t*f t=A0 t ∧ wC a t*g t=Cg t ∧ wC a t*h t=Ch t ∧
 wP a t*(deriv g t-2*f t)=P a t ∧ wP a t*deriv h t=Q a t ∧ 3*wR a t*h t=R a t:=by
 obtain ⟨WA,WC,WP,WR⟩:=actual_hodge_weights a t ha hs
 rw [(actual_gjet t).deriv,(actual_hjet t).deriv,WA,WC,WP,WR]
 have E:(3:ℝ)/sqrt 3=sqrt 3:=by apply (div_eq_iff bpos.ne').2;exact bb.symm
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 · unfold A0 f;field_simp [bpos.ne'] <;> ring
 · unfold Cg g;field_simp [bpos.ne',(D_pos t).ne'] <;> ring
 · unfold Ch h;field_simp [bpos.ne',(D_pos t).ne'] <;> ring
 · unfold gp P f h;field_simp [bpos.ne',(D_pos t).ne'] <;> ring
 · unfold hp Q;field_simp [(D_pos t).ne'] <;> ring
 · unfold h R;calc
    _ = -(3/sqrt 3)*a^2*D t*sin t:=by field_simp [bpos.ne',hs.ne',(D_pos t).ne'] <;> ring
    _ = _ := by rw [E]
lemma actual_A0jet(t:ℝ):HasDerivAt A0 (3*Cg t) t:=by
 apply ((hasDerivAt_sin t).fun_pow 3).congr_deriv;unfold Cg;ring
lemma P_rewrite(a t:ℝ):P a t=6*a^2*h t+a^2*(sin t)^3:=by
 unfold P h;field_simp [(D_pos t).ne'];unfold D;ring
lemma Pjet(a t:ℝ):HasDerivAt (P a) (6*a^2*hp t+3*a^2*Cg t) t:=by
 rw [show P a=(fun x=>6*a^2*h x+a^2*(sin x)^3) by funext x;exact P_rewrite a x]
 apply (((actual_hjet t).const_mul (6*a^2)).add (((hasDerivAt_sin t).fun_pow 3).const_mul (a^2))).congr_deriv
 unfold Cg;ring
lemma Qjet(a t:ℝ):HasDerivAt (Q a) (qd a t) t:=by
 have E:Q a=(fun x=>-sqrt 3*a^2*(7*cos x-5*(cos x)^3-2*(cos x)^5)/D x):=by
  funext x;unfold Q
  rw [show (sin x)^2=1-(cos x)^2 by linarith [sin_sq_add_cos_sq x]] <;> ring
 rw [E]
 have B:=(((hasDerivAt_cos t).const_mul 7).sub (((hasDerivAt_cos t).fun_pow 3).const_mul 5)).sub (((hasDerivAt_cos t).fun_pow 5).const_mul 2)
 apply ((B.const_mul (-sqrt 3*a^2)).div (Djet t) (D_pos t).ne').congr_deriv
 unfold qd;simp only [Pi.sub_apply];unfold D;ring
def first(a m t:ℝ):ℝ:=m*A0 t+3*P a t-18*a^2*h t
def second(a m t:ℝ):ℝ:=m*Cg t+deriv (P a) t-6*a^2*deriv h t
def third(a m t:ℝ):ℝ:=m*Ch t+deriv (Q a) t-2*R a t+6*a^2*(deriv g t-2*f t)
theorem actual_first (a m t:ℝ):first a m t=(m+3*a^2)*(sin t)^3:=by unfold first A0;rw [P_rewrite] <;> ring
theorem actual_second(a m t:ℝ):second a m t=(m+3*a^2)*Cg t:=by unfold second;rw [(Pjet a t).deriv,(actual_hjet t).deriv] <;> ring
theorem actual_third(a t:ℝ):third a (-3*a^2) t=0:=by
 unfold third;rw [(Qjet a t).deriv,(actual_gjet t).deriv]
 have J:(3:ℝ)/sqrt 3=sqrt 3:=(div_eq_iff bpos.ne').2 bb.symm
 have J6:(6:ℝ)/sqrt 3=2*sqrt 3:=by apply (div_eq_iff bpos.ne').2;linear_combination -2*bb
 have C:-3*a^2*Ch t=sqrt 3*a^2*(sin t)^3:=by
  unfold Ch
  calc
   _ = (3/sqrt 3)*a^2*(sin t)^3 := by ring
   _ = _ := by rw [J]
 have G:6*a^2*(2*f t+gp t-2*f t)= -2*sqrt 3*a^2*(sin t)^3*(5-2*(cos t)^2)/(D t)^2:=by
  unfold gp
  calc
   _ = -(6/sqrt 3)*a^2*(sin t)^3*(5-2*(cos t)^2)/(D t)^2 := by ring
   _ = _ := by rw [J6];ring
 rw [C,G];unfold qd R
 have E:(sin t)^3=sin t*(1-(cos t)^2):=by linear_combination sin t*(sin_sq_add_cos_sq t)
 rw [E];field_simp [(D_pos t).ne'];unfold D;ring
theorem actual_all_rows(a m t:ℝ)(hs:0<sin t):
 deriv A0 t-3*Cg t=0 ∧ ((first a m t=0 ∧ second a m t=0 ∧ third a m t=0) ↔ m= -3*a^2):=by
 refine ⟨by rw [(actual_A0jet t).deriv] <;> ring,?_⟩
 constructor
 · intro H;have F:=H.1;rw [actual_first] at F
   rcases mul_eq_zero.mp F with F|F
   · linarith
   · exact False.elim ((pow_ne_zero 3 hs.ne') F)
 · intro H;subst m;rw [actual_first,actual_second,actual_third] <;> ring_nf;simp
theorem actual_mass_units(a:ℝ)(ha:0<a):(-3*a^2)*(2/(3*a^2))= -2:=by field_simp [ha.ne'] <;> ring
theorem actual_standard_dimension(d:ℝ)(hd:2≤d)(h:d*(d-4)= -2):d=2+sqrt 2:=by
 have E:(d-2)^2=2:=by nlinarith
 have H:sqrt ((d-2)^2)=sqrt 2:=congrArg sqrt E
 rw [sqrt_sq (by linarith:0≤d-2)] at H;linarith
#print axioms actual_weighted
#print axioms actual_all_rows
#print axioms actual_mass_units
#print axioms actual_standard_dimension
end AdS5CFT4.Moduli.SO5ChiralFieldEquation
