import AdS5CFT4.Gauge.CCLPTwoFixedCharges
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
/-! Original nonextremal constraints have a nonsingular two-spin
Jacobian at every positive BPS rotation pair. Actual strict Frechet
derivative in x,c,d is calculated before simplifying the endpoint. -/
noncomputable section
namespace AdS5CFT4.Gauge.CCLPTwoFixed
open Real Filter AdS5CFT4.SUSY.IndexHorizon
open scoped Topology
def pa(a b:ℝ):ℝ:=2*(1+a)^2*(a+b)*(1+b)^2*x0 a b/(1-a)
def pb(a b:ℝ):ℝ:=(1+a)^3*(a+b)*(1+b)*x0 a b
def ra(a b:ℝ):ℝ:= -2*ja a b*a*b-jb a b*X b+2*qb a b*a
def rb(a b:ℝ):ℝ:=ja a b*X a+2*jb a b*a*b-2*qb a b*b
def determinant(a b:ℝ):ℝ:=pa a b*rb a b-pb a b*ra a b

def rawT(a b:ℝ):W→L[ℝ]W:=
  ((pa a b • ContinuousLinearMap.fst ℝ ℝ ℝ+pb a b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
   (ra a b • ContinuousLinearMap.fst ℝ ℝ ℝ+rb a b • ContinuousLinearMap.snd ℝ ℝ ℝ))

theorem determinant_factor {a b:ℝ}(ap:0<a)(au:a<1)(bp:0<b)(bu:b<1):
    determinant a b=a*(1+a)^3*(a+b)^2*(1+b)^3*x0 a b*(3+a+b-a*b)/((1-a)^2*(1-b)^2):=by
  simp only [determinant,pa,pb,ra,rb,ja,jb,qb,X,Xi,unitQ,unitJ,x0,rad2]
  field_simp [show 1-a≠0 by linarith,show 1-b≠0 by linarith]
  ring

theorem determinant_pos {a b:ℝ}(ap:0<a)(au:a<1)(bp:0<b)(bu:b<1):0<determinant a b:=by
  have H:0<x0 a b:=by unfold x0 rad2;positivity
  have J:0<3+a+b-a*b:=by nlinarith [mul_pos ap (show 0<1-b by linarith)]
  rw [determinant_factor ap au bp bu]
  positivity

theorem actual_full_jacobian {a b:ℝ}(ap:0<a)(au:a<1)(bp:0<b)(bu:b<1):
    HasStrictFDerivAt (F a b) ((rawT a b).comp (ContinuousLinearMap.snd ℝ ℝ W)) (x0 a b,(a,b)):=by
  let z0:V:=(x0 a b,(a,b))
  have C (k:ℝ):HasStrictFDerivAt (fun _:V=>k) (0:V→L[ℝ]ℝ) z0:=hasStrictFDerivAt_const (𝕜:=ℝ) k z0
  have U:=hasStrictFDerivAt_fst (𝕜:=ℝ) (p:=z0)
  have Wj:=hasStrictFDerivAt_snd (𝕜:=ℝ) (p:=z0)
  have A:=(hasStrictFDerivAt_fst (𝕜:=ℝ) (p:=(a,b))).comp z0 Wj
  have B:=(hasStrictFDerivAt_snd (𝕜:=ℝ) (p:=(a,b))).comp z0 Wj
  have Xc:=(C 1).sub (A.pow 2)
  have Xd:=(C 1).sub (B.pow 2)
  have Q:=((C (qb a b)).mul Xc).mul Xd
  have PP:=((U.add (A.pow 2)).mul (U.add (B.pow 2))).mul ((C 1).add U)
  have J:=(A.mul ((PP.add (Q.pow 2)).add ((((C 2).mul A).mul B).mul Q))).add
    (((U.mul Q).mul B).mul ((C 1).add (A.pow 2)))
  have Pj:=J.sub ((((C (ja a b)).mul U).mul (Xc.pow 2)).mul Xd)
  have Rj:=((((C (ja a b)).mul B).mul Xc).sub (((C (jb a b)).mul A).mul Xd)).sub
    ((C (qb a b)).mul ((B.pow 2).sub (A.pow 2)))
  have D:=Pj.prodMk Rj
  change HasStrictFDerivAt (𝕜:=ℝ) (F a b) _ (x0 a b,(a,b)) at D
  apply D.congr_fderiv
  apply ContinuousLinearMap.ext
  intro z
  apply Prod.ext
  · simp [rawT,z0,pa,pb,qb,ja,jb,unitQ,unitJ,x0,rad2]
    field_simp [show 1-a≠0 by linarith,show 1-b≠0 by linarith]
    ring
  · simp [rawT,z0,ra,rb,X,Xi]
    ring

#print axioms determinant_pos
#print axioms actual_full_jacobian
end AdS5CFT4.Gauge.CCLPTwoFixed
