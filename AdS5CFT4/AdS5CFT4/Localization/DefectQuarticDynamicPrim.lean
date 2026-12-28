import AdS5CFT4.Localization.DefectQuarticDynamicPieces
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-! # Actual primitive and cancelling logarithmic tail
At most three first-order terms contribute a logarithmic
primitive. Their sum of coefficients vanishes exactly. We show
the sum of the primitive limits is zero via ratios tending to
one, not by separately assigning divergent log integrals.
-/
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DefectQuarticDynamicPrim
open DefectQuarticDynamicPieces

def P(c d e s:ℝ):ℝ:=c/2*log s-d/(2*s)-e/(4*s^2)
theorem primitive{p q r s:ℝ}(S:0<s):HasDerivAt (P p q r) (R p q r s/2) s:=by
  unfold P R
  have H:=hasDerivAt_log S.ne'
  have J:=((hasDerivAt_const s q).div ((hasDerivAt_id s).const_mul 2) (by dsimp;positivity))
  have K:=((hasDerivAt_const s r).div ((hasDerivAt_pow 2 s).const_mul 4) (by dsimp;positivity))
  apply (((H.const_mul (p/2)).sub J).sub K).congr_deriv
  simp only [id_eq];field_simp [S.ne'] <;>ring
theorem linear_primitive{p q r a b x:ℝ}(S:0<a*x+b):
    HasDerivAt (fun y ↦P p q r (a*y+b)) (a*R p q r (a*x+b)/2) x:=by
  have L:=((hasDerivAt_id x).const_mul a).add_const b
  apply ((primitive (p:=p) (q:=q) (r:=r) S).comp x L).congr_deriv
  ring

def T(c1 d1 e1 c2 d2 e2 c3 d3 e3 a b d x:ℝ):ℝ:=
  P c1 d1 e1 (2*x+a)+P c2 d2 e2 (2*x+b)+P c3 d3 e3 (2*x+d)
theorem Tjet{c1 d1 e1 c2 d2 e2 c3 d3 e3 a b d x:ℝ}
    (A:0<2*x+a)(B:0<2*x+b)(D:0<2*x+d):
    HasDerivAt (T c1 d1 e1 c2 d2 e2 c3 d3 e3 a b d)
      (R c1 d1 e1 (2*x+a)+R c2 d2 e2 (2*x+b)+R c3 d3 e3 (2*x+d)) x:=by
  unfold T
  apply (((linear_primitive (p:=c1) (q:=d1) (r:=e1) A).add
    (linear_primitive (p:=c2) (q:=d2) (r:=e2) B)).add
    (linear_primitive (p:=c3) (q:=d3) (r:=e3) D)).congr_deriv
  ring

theorem lin_atTop(a:ℝ):Tendsto (fun x:ℝ ↦2*x+a) atTop atTop:=by
  apply tendsto_atTop.2;intro b
  filter_upwards [eventually_ge_atTop ((b-a)/2)] with x X
  linarith
theorem inv_limit(a:ℝ):Tendsto (fun x:ℝ ↦(2*x+a)⁻¹) atTop (𝓝 0):=
  tendsto_inv_atTop_zero.comp (lin_atTop a)
theorem positive_eventually(a:ℝ):∀ᶠx:ℝ in atTop,0<2*x+a:=by
  filter_upwards [eventually_gt_atTop (-a/2)] with x X;linarith
theorem ratio_limit(a b:ℝ):Tendsto (fun x:ℝ ↦(2*x+a)/(2*x+b)) atTop (𝓝 1):=by
  have H:=((inv_limit b).const_mul (a-b)).const_add 1
  have J:Tendsto (fun x:ℝ ↦1+(a-b)*(2*x+b)⁻¹) atTop (𝓝 1):=by simpa using H
  apply J.congr'
  filter_upwards [positive_eventually b] with x X
  field_simp [X.ne'] <;>ring
theorem log_limit(a b:ℝ):Tendsto (fun x:ℝ ↦log ((2*x+a)/(2*x+b))) atTop (𝓝 0):=by
  have E:ContinuousAt log (1:ℝ):=continuousAt_log one_ne_zero
  simpa only [log_one,Function.comp_def] using E.tendsto.comp (ratio_limit a b)
theorem Tlimit(c1 d1 e1 c2 d2 e2 c3 d3 e3 a b d:ℝ)(C:c1+c2+c3=0):
    Tendsto (T c1 d1 e1 c2 d2 e2 c3 d3 e3 a b d) atTop (𝓝 0):=by
  have I:=((log_limit a b).const_mul (c1/2)).add ((log_limit d b).const_mul (c3/2))
  have J:=(((inv_limit a).const_mul (d1/2)).add ((inv_limit b).const_mul (d2/2))).add ((inv_limit d).const_mul (d3/2))
  have K:=((((inv_limit a).pow 2).const_mul (e1/4)).add (((inv_limit b).pow 2).const_mul (e2/4))).add (((inv_limit d).pow 2).const_mul (e3/4))
  have L:(0:ℝ)=c1/2*0+c3/2*0-(d1/2*0+d2/2*0+d3/2*0)-(e1/4*0^2+e2/4*0^2+e3/4*0^2):=by ring
  rw [L]
  apply ((I.sub J).sub K).congr'
  filter_upwards [positive_eventually a,positive_eventually b,positive_eventually d] with x A B D
  unfold T P
  try simp only [Pi.pow_apply]
  rw [log_div A.ne' B.ne',log_div D.ne' B.ne']
  have E:c2= -c1-c3:=by linarith
  rw [E]
  simp only [div_eq_mul_inv,mul_inv,←inv_pow]
  ring

def leftPrim(t x:ℝ):ℝ:= -T (a1 t) (-a2 t) (a3 t) (-v1 t) (v2 t) (-v3 t) (-w1 t) (w2 t) (-w3 t)
    t 1 (t+1) (-x)
def rightPrim(t:ℝ):ℝ→ℝ:=T (a1 t) (a2 t) (a3 t) (-v1 t) (-v2 t) (-v3 t) (-w1 t) (-w2 t) (-w3 t)
    (-t) (-1) (-t-1)
def midLPrim(t x:ℝ):ℝ:= -P (-w1 t) (w2 t) (-w3 t) (t+1-2*x)+kL t*x
def midRPrim(t x:ℝ):ℝ:=P (a1 t) (a2 t) (a3 t) (2*x-t)+kR t*x

theorem left_jet{t x:ℝ}(T0:0<t)(T1:t<1)(X:x≤0):
    HasDerivAt (leftPrim t) (left t x) x:=by
  have H:=Tjet (c1:=a1 t) (d1:=-a2 t) (e1:=a3 t) (c2:=-v1 t) (d2:=v2 t) (e2:=-v3 t)
    (c3:=-w1 t) (d3:=w2 t) (e3:=-w3 t) (x:=-x) (a:=t) (b:=1) (d:=t+1)
    (by linarith) (by linarith) (by linarith)
  unfold leftPrim
  apply ((H.comp x (hasDerivAt_id x).neg).neg).congr_deriv
  unfold left
  try simp only [id_eq]
  rw [show 2*(-x)+t=t-2*x by ring,show 2*(-x)+1=1-2*x by ring,show 2*(-x)+(t+1)=t+1-2*x by ring]
  ring
theorem right_jet{t x:ℝ}(T0:0<t)(T1:t<1)(X:1≤x):
    HasDerivAt (rightPrim t) (right t x) x:=by
  unfold rightPrim right
  convert Tjet (c1:=a1 t) (d1:=a2 t) (e1:=a3 t) (c2:=-v1 t) (d2:=-v2 t) (e2:=-v3 t)
    (c3:=-w1 t) (d3:=-w2 t) (e3:=-w3 t) (x:=x) (a:=-t) (b:=-1) (d:=-t-1)
    (by linarith) (by linarith) (by linarith) using 1
  rw [show 2*x+(-t-1)=2*x-t-1 by ring];rfl

theorem midL_jet{t x:ℝ}(T0:0<t)(T1:t<1)(X0:0≤x)(X1:x≤t):
    HasDerivAt (midLPrim t) (midL t x) x:=by
  have H:=linear_primitive (p:=-w1 t) (q:=w2 t) (r:=-w3 t) (a:=-2) (b:=t+1) (x:=x) (by linarith)
  unfold midLPrim
  convert (H.neg.add ((hasDerivAt_id x).const_mul (kL t))) using 1
  · funext y;simp only [Pi.add_apply,Pi.neg_apply,id_eq];rw [show (-2)*y+(t+1)=t+1-2*y by ring]
  · unfold midL;rw [show (-2:ℝ)*x+(t+1)=t+1-2*x by ring];ring
theorem midR_jet{t x:ℝ}(T0:0<t)(T1:t<1)(X0:t≤x)(X1:x≤1):
    HasDerivAt (midRPrim t) (midR t x) x:=by
  have H:=linear_primitive (p:=a1 t) (q:=a2 t) (r:=a3 t) (a:=2) (b:=-t) (x:=x) (by linarith)
  unfold midRPrim
  convert (H.add ((hasDerivAt_id x).const_mul (kR t))) using 1
  · funext y;simp only [Pi.add_apply,id_eq];rw [show 2*y+-t=2*y-t by ring]
  · unfold midR;rw [show 2*x+-t=2*x-t by ring];ring
theorem left_limit{t:ℝ}(T0:0<t)(T1:t<1):Tendsto (leftPrim t) atBot (𝓝 0):=by
  have H:=Tlimit (a1 t) (-a2 t) (a3 t) (-v1 t) (v2 t) (-v3 t) (-w1 t) (w2 t) (-w3 t)
    t 1 (t+1) (by linarith [cancellation T0 T1])
  unfold leftPrim
  simpa only [neg_zero,Function.comp_def] using (H.comp tendsto_neg_atBot_atTop).neg
theorem right_limit{t:ℝ}(T0:0<t)(T1:t<1):Tendsto (rightPrim t) atTop (𝓝 0):=
  Tlimit (a1 t) (a2 t) (a3 t) (-v1 t) (-v2 t) (-v3 t) (-w1 t) (-w2 t) (-w3 t)
    (-t) (-1) (-t-1) (by linarith [cancellation T0 T1])
#print axioms primitive
#print axioms Tlimit
#print axioms left_jet
#print axioms right_jet
#print axioms left_limit
#print axioms right_limit
end AdS5CFT4.Localization.DefectQuarticDynamicPrim
