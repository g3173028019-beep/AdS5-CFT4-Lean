import AdS5CFT4.Localization.CurvatureWeakKernelExpansion
import AdS5CFT4.Localization.CurvatureNotebookWeakCoefficient
import AdS5CFT4.Localization.CurvatureWeakJetLimit
/-! The actual product with the physical scalar kernel's
Taylor coefficients. The same measured lower moments and
second Laurent block used in the source certificate now
control the true analytic integral and its limit. -/
noncomputable section
open Complex Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.CurvatureWeakJet
open AdS5CFT4.Localization.CurvatureContour (circle2 w z zinv)
open AdS5CFT4.Localization.CurvatureNotebook
open AdS5CFT4.Localization.CuspLaurent (char char_zero)

lemma d_eval(f P:ℂ)(p:Point):eval f P p d.c1=uC p:=by
  rw [uC_actual]
  simp [d,U,V,X,iX,Y,iY,mono,eval,monEval,add,smul,char_zero,w,z,zinv]
  ring

lemma shift1(f P:ℂ)(p:Point)(J:Jet):eval f P p (J*d).c1=eval f P p J.c0*uC p:=by
  change eval f P p (add (mul J.c0 d.c1) (mul J.c1 d.c0))=_
  rw [eval_add,eval_mul,eval_mul,d_eval]
  simp [d,eval]

lemma shift2(f P:ℂ)(p:Point)(J:Jet):eval f P p (J*d).c2=eval f P p J.c1*uC p:=by
  change eval f P p (add (add (mul J.c0 d.c2) (mul J.c1 d.c1)) (mul J.c2 d.c0))=_
  simp only [eval_add,eval_mul,d_eval]
  simp [d,eval]

lemma shift_square(f P:ℂ)(p:Point)(J:Jet):eval f P p (J*d*d).c2=eval f P p J.c0*(uC p)^2:=by
  rw [shift2,shift1]
  ring

def measuredProduct{r:ℝ}{f k:ℝ→Point→ℂ}{φ P:ℂ}{J:Jet}{a b c:ℂ}
    (F:EvalExpansion r f φ P J)
    (K:Expansion r k (fun _=>a) (fun p=>b*uC p) (fun p=>c*(uC p)^2)):
    Expansion r (fun g p=>f g p*k g p)
      (fun p=>a*eval φ P p J.c0)
      (fun p=>a*eval φ P p J.c1+b*eval φ P p (J*d).c1)
      (block J φ P a b c):=by
  convert mulExpansion (F:Expansion r f (fun p=>eval φ P p J.c0)
    (fun p=>eval φ P p J.c1) (fun p=>eval φ P p J.c2)) K using 1
  · funext p
    ring
  · funext p
    rw [shift1]
    ring
  · funext p
    unfold block
    rw [shift2,shift_square]
    ring

theorem measured_product_limit{r:ℝ}{f k:ℝ→Point→ℂ}{φ P:ℂ}{J:Jet}{a b c:ℂ}
    (F:EvalExpansion r f φ P J)
    (K:Expansion r k (fun _=>a) (fun p=>b*uC p) (fun p=>c*(uC p)^2))
    (R:0<r)(A:(∫p,eval φ P p J.c0 ∂circle2)=0)
    (B:(∫p,eval φ P p J.c1 ∂circle2)=0)
    (C:(∫p,eval φ P p (J*d).c1 ∂circle2)=0):
    Tendsto (fun g:ℝ=>(∫p,f g p*k g p ∂circle2)/(g:ℂ)^2)
      (𝓝[>] (0:ℝ)) (𝓝 (∫p,block J φ P a b c p ∂circle2)):=by
  apply actual_second_limit (measuredProduct F K) R
  · rw [integral_const_mul,A,mul_zero]
  · have IF:Integrable (fun p=>a*eval φ P p J.c1) circle2:=
      (eval_integrable φ P J.c1).const_mul _
    have IK:Integrable (fun p=>b*eval φ P p (J*d).c1) circle2:=
      (eval_integrable φ P (J*d).c1).const_mul _
    rw [integral_add IF IK,integral_const_mul,integral_const_mul,B,C,mul_zero,mul_zero,add_zero]

#print axioms measured_product_limit
end AdS5CFT4.Localization.CurvatureWeakJet
