import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic
/-! # Actual radial homotopy of a two-form on the Poincaré patch
The chart is the genuine open half-space z>0, not a compact box or a
constant-polarization ansatz. The primitive is a line integral of the
actual varying field. Establish real Fréchet differentiation under
that integral with C¹ coefficients on the physical domain. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Odderon.Gauge
open Real Complex MeasureTheory Set Filter ContinuousLinearMap Finset
open scoped Topology BigOperators

abbrev Chart:=Fin 5→ℝ
abbrev TwoForm:=Fin 5→Fin 5→Chart→ℂ
def upper:Set Chart:={x|0<x 4}
def axis(i:Fin 5):Chart:=fun j=>if j=i then 1 else 0
def pd(f:Chart→ℂ)(x:Chart)(i:Fin 5):ℂ:=fderiv ℝ f x (axis i)
def path(b x:Chart)(t:ℝ):Chart:=b+t•(x-b)
def tube:Set (Chart×ℝ):=upper ×ˢ Icc (0:ℝ) 1
def integrand(B:TwoForm)(b:Chart)(k i:Fin 5)(x:Chart)(t:ℝ):ℂ:=
    ((t*(x k-b k):ℝ):ℂ)*B k i (path b x t)
def term(B:TwoForm)(b:Chart)(k i:Fin 5)(x:Chart):ℂ:=
    ∫t in (0:ℝ)..1,integrand B b k i x t
def primitive(B:TwoForm)(b:Chart)(i:Fin 5)(x:Chart):ℂ:=∑k,term B b k i x

theorem upper_open:IsOpen upper:=isOpen_lt continuous_const (continuous_apply 4)
theorem path_in {b x:Chart}(B:b∈upper)(X:x∈upper){t:ℝ}(T:t∈Icc (0:ℝ) 1):
    path b x t∈upper:=by
  change 0<b 4 at B;change 0<x 4 at X
  change 0<b 4+t*(x 4-b 4)
  have K:0<(1-t)*b 4+t*x 4:=by
    have A:=mul_nonneg (sub_nonneg.mpr T.2) B.le
    have C:=mul_nonneg T.1 X.le
    by_cases P:t=0
    · simp [P,B]
    · exact add_pos_of_nonneg_of_pos A (mul_pos (lt_of_le_of_ne T.1 (Ne.symm P)) X)
  linarith

theorem path_smooth(b:Chart):ContDiff ℝ 1 (fun p:Chart×ℝ=>path b p.1 p.2):=by
  unfold path;fun_prop

theorem integrand_smooth {B:TwoForm}(C:∀i j,ContDiffOn ℝ 1 (B i j) upper)
    {b:Chart}(HB:b∈upper)(k i:Fin 5):
    ContDiffOn ℝ 1 (Function.uncurry (integrand B b k i)) tube:=by
  have P:MapsTo (fun p:Chart×ℝ=>path b p.1 p.2) tube upper:=
    fun p H=>path_in HB H.1 H.2
  have D:ContDiffOn ℝ 1 (fun p:Chart×ℝ=>B k i (path b p.1 p.2)) tube:=
    (C k i).comp (path_smooth b).contDiffOn P
  have F:ContDiff ℝ 1 (fun p:Chart×ℝ=>((p.2*(p.1 k-b k):ℝ):ℂ)):=by
    exact Complex.ofRealCLM.contDiff.comp (by fun_prop)
  exact F.contDiffOn.mul D

theorem path_deriv (b x:Chart)(t:ℝ):
    HasFDerivAt (fun y=>path b y t) (t•ContinuousLinearMap.id ℝ Chart) x:=by
  unfold path
  have H:HasFDerivAt (fun y:Chart=>y-b) (ContinuousLinearMap.id ℝ Chart) x:=(hasFDerivAt_id x).sub_const b
  exact (H.const_smul t).const_add b

theorem pd_integrand {B:TwoForm}(C:∀i j,ContDiffOn ℝ 1 (B i j) upper)
    {b x:Chart}(HB:b∈upper)(HX:x∈upper)(k i l:Fin 5)
    {t:ℝ}(T:t∈Icc (0:ℝ) 1):
    pd (fun y=>integrand B b k i y t) x l=
      (t:ℂ)*((if k=l then B k i (path b x t) else 0)+
       ((x k-b k:ℝ):ℂ)*(t:ℂ)*pd (B k i) (path b x t) l):=by
  have V:ContDiffAt ℝ 1 (B k i) (path b x t):=
    (C k i).contDiffAt (upper_open.mem_nhds (path_in HB HX T))
  have D:HasFDerivAt (fun y=>B k i (path b y t))
      ((fderiv ℝ (B k i) (path b x t)).comp (t•ContinuousLinearMap.id ℝ Chart)) x:=
    (V.differentiableAt (by norm_num)).hasFDerivAt.comp x (path_deriv b x t)
  let Q:Chart→L[ℝ] ℝ:=ContinuousLinearMap.proj k
  have S:HasFDerivAt (fun y:Chart=>t*(y k-b k)) (t•Q) x:=by
    exact (Q.hasFDerivAt.sub_const (b k)).const_smul t
  have F:HasFDerivAt (fun y:Chart=>((t*(y k-b k):ℝ):ℂ))
      (Complex.ofRealCLM.comp (t•Q)) x:=
    Complex.ofRealCLM.hasFDerivAt.comp x S
  unfold pd integrand
  have G:HasFDerivAt (fun y:Chart=>((t*(y k-b k):ℝ):ℂ)*B k i (path b y t)) _ x:=F.mul D
  rw [G.fderiv]
  simp [Q,axis,Algebra.smul_def]
  split <;>simp_all <;>ring

theorem term_diff {B:TwoForm}(C:∀i j,ContDiffOn ℝ 1 (B i j) upper)
    {b x:Chart}(HB:b∈upper)(HX:x∈upper)(k i:Fin 5):
    HasFDerivAt (term B b k i)
      (∫t in (0:ℝ)..1,fderiv ℝ (fun y=>integrand B b k i y t) x) x:=by
  have H:=integrand_smooth C HB k i
  apply intervalIntegral.hasFDerivAt_integral_of_contDiffOn (upper_open.mem_nhds HX)
  simpa only [tube,Set.uIcc_of_le zero_le_one] using H

set_option maxHeartbeats 800000 in
theorem term_pd {B:TwoForm}(C:∀i j,ContDiffOn ℝ 1 (B i j) upper)
    {b x:Chart}(HB:b∈upper)(HX:x∈upper)(k i l:Fin 5):
    pd (term B b k i) x l=∫t in (0:ℝ)..1,(t:ℂ)*(
      (if k=l then B k i (path b x t) else 0)+
      ((x k-b k:ℝ):ℂ)*(t:ℂ)*pd (B k i) (path b x t) l):=by
  have H:ContDiffOn ℝ 1 (Function.uncurry (integrand B b k i)) (upper ×ˢ Icc (0:ℝ) 1):=integrand_smooth C HB k i
  have K:ContinuousOn (fun p:Chart×ℝ=>fderiv ℝ (fun y=>integrand B b k i y p.2) p.1) tube:=
    (H.fderiv_left (f:=integrand B b k i) upper_open (n:=0)).continuousOn
  have V:ContinuousOn (fun t:ℝ=>fderiv ℝ (fun y=>integrand B b k i y t) x) (Icc (0:ℝ) 1):=
    K.comp (continuous_const.prodMk continuous_id).continuousOn (fun t T=>⟨HX,T⟩)
  have I:IntervalIntegrable (fun t:ℝ=>fderiv ℝ (fun y=>integrand B b k i y t) x) volume 0 1:=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one V
  unfold pd
  rw [(term_diff C HB HX k i).fderiv,ContinuousLinearMap.intervalIntegral_apply I]
  apply intervalIntegral.integral_congr
  intro t T
  rw [Set.uIcc_of_le zero_le_one] at T
  exact pd_integrand C HB HX k i l T

end AdS5CFT4.Perturbative.Odderon.Gauge
#print axioms AdS5CFT4.Perturbative.Odderon.Gauge.term_pd
