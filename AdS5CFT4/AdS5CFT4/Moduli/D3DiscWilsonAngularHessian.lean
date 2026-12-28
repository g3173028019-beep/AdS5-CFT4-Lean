import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Moduli.D3DiscWilsonAngular
open Real Set Filter Matrix
open scoped Topology
/-- hep-th/0612139v3 eq4.9–4.13 dimensionless units, u>0.
V=u²+cos²θ, H=(u²V)⁻¹; static quark x(u), angle θ(t,u). -/
def B(u x:ℝ):ℝ:=1/(u^2+1)+u^2*x^2
def gram(s u V x r t:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  !![-1/s+s*V*t^2,s*V*t*r;s*V*t*r,x^2/s+s*V/(u^2+1)+s*V*r^2]
lemma gram_det_raw(s u V x r t:ℝ)(hs:0<s):-(gram s u V x r t).det=
    x^2/s^2+V/(u^2+1)+V*r^2-V*t^2*x^2-s^2*V^2*t^2/(u^2+1):=by
  unfold gram;rw [Matrix.det_fin_two_of]
  field_simp [hs.ne',show u^2+1≠0 by positivity] <;>ring
theorem actual_gram_det(s u V x r t:ℝ)(hs:0<s)(hu:0<u)(hV:0<V)(warp:s^2=1/(u^2*V)):
    -(gram s u V x r t).det=V*(B u x*(1-t^2/u^2)+r^2):=by
  rw [gram_det_raw s u V x r t hs,warp]
  unfold B
  field_simp [hu.ne',hV.ne',show u^2+1≠0 by positivity] <;>ring
/-- True determinant along angular jets theta=e*z, ∂u theta=e*v, ∂t theta=e*w. -/
def CV(u z e:ℝ):ℝ:=u^2+cos (e*z)^2
def K(u x v w:ℝ):ℝ:=v^2-B u x*w^2/u^2
def R(u x v w e:ℝ):ℝ:=B u x+e^2*K u x v w
def dC(z e:ℝ):ℝ:= -2*z*cos (e*z)*sin (e*z)
def dR(u x v w e:ℝ):ℝ:=2*e*K u x v w
def detPath(u x z v w e:ℝ):ℝ:=CV u z e*R u x v w e
def detSlope(u x z v w e:ℝ):ℝ:=dC z e*R u x v w e+CV u z e*dR u x v w e
theorem actual_path(u x z v w e:ℝ)(hu:0<u):
    -(gram (sqrt (1/(u^2*CV u z e))) u (CV u z e) x (e*v) (e*w)).det=detPath u x z v w e:=by
  have hV:0<CV u z e:=by unfold CV;positivity
  have hp:0<1/(u^2*CV u z e):=by positivity
  rw [actual_gram_det _ _ _ _ _ _ (sqrt_pos.mpr hp) hu hV (sq_sqrt hp.le)]
  unfold detPath R K;ring
lemma cJet(u z e:ℝ):HasDerivAt (CV u z) (dC z e) e:=by
  have h:=((((hasDerivAt_id' e).mul_const z).cos).fun_pow 2).const_add (u^2)
  apply h.congr_deriv
  unfold dC;norm_num <;>ring
lemma rJet(u x v w e:ℝ):HasDerivAt (R u x v w) (dR u x v w e) e:=by
  apply (((hasDerivAt_pow 2 e).mul_const (K u x v w)).const_add (B u x)).congr_deriv
  unfold dR;norm_num <;>ring
lemma dcJet(z:ℝ):HasDerivAt (dC z) (-2*z^2) 0:=by
  have h:=(((hasDerivAt_id' (0:ℝ)).mul_const z).cos).const_mul (-2*z)
  apply (h.mul (((hasDerivAt_id' (0:ℝ)).mul_const z).sin)).congr_deriv
  norm_num <;>ring
lemma drJet(u x v w:ℝ):HasDerivAt (dR u x v w) (2*K u x v w) 0:=by
  apply (((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const (K u x v w)).congr_deriv
  norm_num
theorem detJet(u x z v w e:ℝ):HasDerivAt (detPath u x z v w) (detSlope u x z v w e) e:=by exact (cJet u z e).mul (rJet u x v w e)
theorem detSlopeJet(u x z v w:ℝ):HasDerivAt (detSlope u x z v w) (-2*z^2*B u x+2*(u^2+1)*K u x v w) 0:=by
  apply (((dcJet z).mul (rJet u x v w 0)).add ((cJet u z 0).mul (drJet u x v w))).congr_deriv
  norm_num [CV,R,dC,dR];ring
/-- Generic exact sqrt-chain at stationary positive determinant. -/
lemma sqrt_stationary {D D1:ℝ→ℝ}{d2:ℝ}(h:∀e,HasDerivAt D (D1 e) e)(hp:0<D 0)(h0:D1 0=0)(h1:HasDerivAt D1 d2 0):
    HasDerivAt (deriv (fun e=>sqrt (D e))) (d2/(2*sqrt (D 0))) 0:=by
  have den:=((h 0).sqrt hp.ne').const_mul 2
  have hn:2*sqrt (D 0)≠0:=by positivity
  have G:HasDerivAt (fun e=>D1 e/(2*sqrt (D e))) (d2/(2*sqrt (D 0))) 0:=by
    apply (h1.div den hn).congr_deriv
    rw [h0];field_simp [(sqrt_pos.mpr hp).ne'] <;>ring
  apply G.congr_of_eventuallyEq
  have E:∀ᶠ e in 𝓝 (0:ℝ),0<D e:=(h 0).continuousAt.tendsto (Ioi_mem_nhds hp)
  filter_upwards [E] with e he
  exact ((h e).sqrt he.ne').deriv
def S(u x:ℝ):ℝ:=sqrt ((u^2+1)*B u x)
theorem actual_angular_Hessian(u x z v w:ℝ)(hu:0<u):
    HasDerivAt (deriv (fun e=>sqrt (detPath u x z v w e)))
      ((u^2+1)/S u x*v^2-S u x/(u^2+1)*z^2-S u x/u^2*w^2) 0:=by
  have bp:0<B u x:=by unfold B;positivity
  have hp:0<detPath u x z v w 0:=by norm_num [detPath,CV,R];positivity
  have h0:detSlope u x z v w 0=0:=by norm_num [detSlope,dC,dR]
  apply (sqrt_stationary (detJet u x z v w) hp h0 (detSlopeJet u x z v w)).congr_deriv
  have ss:(S u x)^2=(u^2+1)*B u x:=sq_sqrt (by positivity)
  have sp:0<S u x:=sqrt_pos.mpr (by positivity)
  change (-2*z^2*B u x+2*(u^2+1)*K u x v w)/(2*sqrt (detPath u x z v w 0))=_
  have e:sqrt (detPath u x z v w 0)=S u x:=by simp [detPath,CV,R,S]
  rw [e];unfold K
  have BS:B u x=(S u x)^2/(u^2+1):=by rw [ss];field_simp
  rw [BS];field_simp [hu.ne',sp.ne',show u^2+1≠0 by positivity] <;>ring
def p(u x:ℝ):ℝ:=(u^2+1)/S u x
def r(u x:ℝ):ℝ:=S u x/(u^2+1)
def q(u x:ℝ):ℝ:=S u x/u^2
theorem actual_weights(u x:ℝ)(hu:0<u):0<p u x ∧ 0<r u x ∧ 0<q u x ∧ p u x*r u x=1:=by
  have sp:0<S u x:=by unfold S B;positivity
  refine ⟨by unfold p;positivity,by unfold r;positivity,by unfold q;positivity,?_⟩
  unfold p r;field_simp [sp.ne',show u^2+1≠0 by positivity]
#print axioms actual_gram_det
#print axioms actual_path
#print axioms actual_angular_Hessian
#print axioms actual_weights
end AdS5CFT4.Moduli.D3DiscWilsonAngular
