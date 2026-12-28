import AdS5CFT4.Localization.CurvatureWeakExp
import AdS5CFT4.Localization.CurvatureWeakJetLimit
/-! Exact entire exponential jet inside an arbitrary actual
compact-circle integral with a continuous two-point weight.
Used for full Laurent/Cauchy coefficients at finite coupling,
not finitely truncated Bessel sums. -/
noncomputable section
open Complex Real Set MeasureTheory
namespace AdS5CFT4.Localization.CurvatureWeakJet
open AdS5CFT4.Localization.SchurGas (circle)
open AdS5CFT4.Localization.CurvatureContour (circle_int)

lemma circle_param_cont {X:Type*}[TopologicalSpace X][FirstCountableTopology X][LocallyCompactSpace X]
    {f:X→ℝ→ℂ}(F:Continuous (Function.uncurry f)):
    Continuous (fun x=>∫s,f x s ∂circle):=by
  unfold circle
  have H:=continuous_parametric_integral_of_continuous (μ:=volume) F
    (isCompact_Icc (a:=(0:ℝ)) (b:=(1:ℝ)))
  have E:(fun x:X=>∫s in Ioc (0:ℝ) 1,f x s)=(fun x:X=>∫s in Icc (0:ℝ) 1,f x s):=by
    funext x
    rw [integral_Icc_eq_integral_Ioc]
  rw [E]
  exact H

def expMeasure(w:Point→ℝ→ℂ)(v:ℝ→ℂ)(h:ℝ)(p:Point):ℂ:=∫s,w p s*Complex.exp ((h:ℂ)*v s) ∂circle
def expM0(w:Point→ℝ→ℂ)(p:Point):ℂ:=∫s,w p s ∂circle
def expM1(w:Point→ℝ→ℂ)(v:ℝ→ℂ)(p:Point):ℂ:=∫s,w p s*v s ∂circle
def expM2(w:Point→ℝ→ℂ)(v:ℝ→ℂ)(p:Point):ℂ:=∫s,w p s*(v s)^2/2 ∂circle
def expMRem(w:Point→ℝ→ℂ)(v:ℝ→ℂ)(h:ℝ)(p:Point):ℂ:=
  (h:ℂ)*(∫s,w p s*(v s)^3*expTail ((h:ℂ)*v s) ∂circle)

lemma weight_cont_point {w:Point→ℝ→ℂ}(W:Continuous (Function.uncurry w))(p:Point):
    Continuous (w p):=W.comp (continuous_const.prodMk continuous_id)

theorem actual_exp_measure(w:Point→ℝ→ℂ)(v:ℝ→ℂ)(W:Continuous (Function.uncurry w))
    (V:Continuous v)(h:ℝ)(p:Point):
    expMeasure w v h p=expM0 w p+(h:ℂ)*expM1 w v p+(h:ℂ)^2*(expM2 w v p+expMRem w v h p):=by
  have WP:=weight_cont_point W p
  have A:Integrable (w p) circle:=circle_int _ WP
  have B:Integrable (fun s=>(h:ℂ)*(w p s*v s)) circle:=
    circle_int _ ((WP.mul V).const_mul _)
  have C:Integrable (fun s=>(h:ℂ)^2*(w p s*(v s)^2/2)) circle:=
    circle_int _ (((WP.mul (V.pow 2)).div_const 2).const_mul _)
  have D:Integrable (fun s=>(h:ℂ)^3*(w p s*(v s)^3*expTail ((h:ℂ)*v s))) circle:=
    circle_int _ (((WP.mul (V.pow 3)).mul (expTail_cont.comp (V.const_mul _))).const_mul _)
  have AB:Integrable (fun s=>w p s+(h:ℂ)*(w p s*v s)) circle:=A.add B
  have ABC:Integrable (fun s=>w p s+(h:ℂ)*(w p s*v s)+(h:ℂ)^2*(w p s*(v s)^2/2)) circle:=AB.add C
  have E(s:ℝ):w p s*Complex.exp ((h:ℂ)*v s)=
    w p s+(h:ℂ)*(w p s*v s)+(h:ℂ)^2*(w p s*(v s)^2/2)+
      (h:ℂ)^3*(w p s*(v s)^3*expTail ((h:ℂ)*v s)):=by
    rw [actual_exp]
    ring
  unfold expMeasure expM0 expM1 expM2 expMRem
  simp_rw [E]
  rw [integral_add ABC D,integral_add AB C,integral_add A B,
    integral_const_mul,integral_const_mul,integral_const_mul]
  ring

def circleExpExpansion(r:ℝ)(w:Point→ℝ→ℂ)(v:ℝ→ℂ)(W:Continuous (Function.uncurry w))(V:Continuous v):
    Expansion r (expMeasure w v) (expM0 w) (expM1 w v) (expM2 w v) where
  rem:=expMRem w v
  identity:=fun h _ p=>actual_exp_measure w v W V h p
  a_cont:=circle_param_cont W
  b_cont:=circle_param_cont (W.mul (V.comp continuous_snd))
  c_cont:=circle_param_cont ((W.mul ((V.comp continuous_snd).pow 2)).div_const 2)
  rem_cont:=by
    have A:Continuous (fun q:T×ℝ=>w q.1.2 q.2):=W.comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    have B:Continuous (fun q:T×ℝ=>v q.2):=V.comp continuous_snd
    have H:Continuous (fun q:T×ℝ=>(q.1.1:ℂ)):=Complex.continuous_ofReal.comp
      (continuous_fst.comp continuous_fst)
    have Q:Continuous (fun q:T×ℝ=>w q.1.2 q.2*(v q.2)^3*expTail ((q.1.1:ℂ)*v q.2)):=
      (A.mul (B.pow 3)).mul (expTail_cont.comp (H.mul B))
    have J:Continuous (fun q:T=>∫s,w q.2 s*(v s)^3*expTail ((q.1:ℂ)*v s) ∂circle):=
      circle_param_cont Q
    exact ((Complex.continuous_ofReal.comp continuous_fst).mul J).continuousOn
  rem_zero:=by intro p;simp [expMRem]

lemma circleExp_cont(g:ℝ)(w:Point→ℝ→ℂ)(v:ℝ→ℂ)(W:Continuous (Function.uncurry w))(V:Continuous v):
    Continuous (expMeasure w v g):=
  circle_param_cont (W.mul (((V.comp continuous_snd).const_mul _).cexp))

#print axioms actual_exp_measure
#print axioms circleExpExpansion
end AdS5CFT4.Localization.CurvatureWeakJet
