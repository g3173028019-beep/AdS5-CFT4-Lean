import AdS5CFT4.Moduli.D3NearVolterra
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue

/-! Conserved physical Wronskians of *any* two full-warp waves
at the same real frequency. Conjugation is genuine complex
conjugation of both Cauchy coordinates, not a second independent
outgoing-boundary datum. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Near
open Complex Real Set Filter
open scoped Topology
def cc {a:ℝ}(D:Data a):Data a where
  g:=fun t↦star (D.g t)
  v:=fun t↦star (D.v t)
  d:=fun t h↦(D.d t h).star
  dd:=fun t h↦by simpa [mul_comm] using (D.dd t h).star
def scaledW {a:ℝ}(D E:Data a)(t:ℝ):ℂ:=(D.g t*E.v t-D.v t*E.g t)/(t:ℂ)^3
theorem dW {a t:ℝ}(D E:Data a)(ht:0<t):HasDerivAt (scaledW D E) 0 t:=by
  have z:(t:ℂ)≠0:=by exact_mod_cast ht.ne'
  have pw:HasDerivAt (fun s:ℝ↦(s:ℂ)^3) (3*(t:ℂ)^2) t:=by simpa using ((hasDerivAt_id t).fun_pow 3).ofReal_comp
  have da:= ((D.d t ht).fun_mul (E.dd t ht)).fun_sub ((D.dd t ht).fun_mul (E.d t ht))
  apply (da.div pw (pow_ne_zero 3 z)).congr_deriv;field_simp;ring
theorem conserved {a:ℝ}(D E:Data a){x y:ℝ}(hx:0<x)(hy:0<y):scaledW D E x=scaledW D E y:=by
  have eq:EqOn (scaledW D E) (fun _↦scaledW D E y) (Ioi 0):=
    isOpen_Ioi.eqOn_of_deriv_eq isPreconnected_Ioi
      (fun t ht↦(dW D E ht).differentiableAt.differentiableWithinAt) (differentiableOn_const _)
      (fun t ht↦by rw [(dW D E ht).deriv,deriv_const]) hy rfl
  exact eq hx
theorem eval_infty {a:ℝ}(D E:Data a){c:ℂ}
    (inf:Tendsto (scaledW D E) atTop (𝓝 c)){x:ℝ}(hx:0<x):scaledW D E x=c :=by
  have h:Tendsto (scaledW D E) atTop (𝓝 (scaledW D E x)):=by
    apply tendsto_const_nhds.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using conserved D E hx ht
  exact tendsto_nhds_unique h inf

#print axioms conserved
end AdS5CFT4.Moduli.Absorb.Near
