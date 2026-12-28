import AdS5CFT4.Gauge.NullPlaneCutField
import AdS5CFT4.Moduli.ShapePlaneWork
/-! Weak stationarity on real finite positive-depth boxes.
Reuse the checked general-dimensional Stokes/weighted-work lemma
from ShapePlaneWork. The weighted current's genuine scalar
coordinate derivatives come from our kernel convolution; only
ordinary Fréchet differentiability/continuity of the controlled
branch and compact fixed-face tests are assumed. The resulting
zero work is precisely the integral of the original second-normal
area derivative, not a nonlinear global minimum claim. -/
noncomputable section
namespace AdS5CFT4.Gauge.NullPlane
open Real MeasureTheory Set Filter
open scoped Topology
abbrev ShapeV:=AdS5CFT4.Moduli.Shape.V
def clWeight (q:World):ℝ:=weight (q 0)
theorem line_eq (q:World) (i:Fin 3) (s:ℝ):shift q i s=q+s • Pi.single i (1:ℝ):=by
  funext j
  by_cases h:i=j
  · subst j;simp [shift,Pi.single_apply,Pi.smul_apply,smul_eq_mul]
  · simp [shift,Pi.single_apply,h,Ne.symm h,Pi.smul_apply,smul_eq_mul]
theorem direction_grad {F:World→ℝ} {q:World} (H:DifferentiableAt ℝ F q) (i:Fin 3):
    HasDerivAt (fun s=>F (shift q i s)) (AdS5CFT4.Moduli.Shape.grad F q i) 0:=by
  have D:HasDerivAt (fun s:ℝ=>q+s • Pi.single i (1:ℝ)) (Pi.single i 1) 0:=by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const (Pi.single i (1:ℝ))).const_add q)
  simp_rw [line_eq]
  simpa [Function.comp_def,AdS5CFT4.Moduli.Shape.grad] using H.hasFDerivAt.comp_hasDerivAt_of_eq 0 D (by simp)
theorem frechet_cut_gradient {D:Set ℂ} {R:ℝ} (hD:MeasurableSet D) (bd:D⊆Metric.closedBall (0:ℂ) R)
    {bdy:ℂ→ℝ} (B:Continuous bdy) (q:World) (zp:0<q 0)
    (H:DifferentiableAt ℝ (cutGraph D bdy) q) (i:Fin 3):
    AdS5CFT4.Moduli.Shape.grad (cutGraph D bdy) q i=cutGradient D bdy q i:=by
  exact (direction_grad H i).unique (actual_cut_gradient hD bd B q zp i)
def cutFlux (D:Set ℂ) (bdy:ℂ→ℝ) (q:World) (i:Fin 3):ℝ:=clWeight q*cutGradient D bdy q i
theorem near_positive (q:World) (zp:0<q 0) (i:Fin 3):
    ∀ᶠ s:ℝ in 𝓝 (0:ℝ),0<shift q i s 0:=by
  have H:ContinuousAt (fun s:ℝ=>shift q i s 0) 0:=(shift_jet q i 0).continuousAt
  have E:0<shift q i 0 0:=by simpa [shift] using zp
  exact H.tendsto.eventually (Ioi_mem_nhds E)
theorem flux_grad_match {D:Set ℂ} {R:ℝ} (hD:MeasurableSet D) (bd:D⊆Metric.closedBall (0:ℂ) R)
    {bdy:ℂ→ℝ} (B:Continuous bdy) (q:World) (zp:0<q 0)
    (H:∀q:World,0<q 0→DifferentiableAt ℝ (cutGraph D bdy) q) (i:Fin 3)
    (J:DifferentiableAt ℝ (fun x=>clWeight x*AdS5CFT4.Moduli.Shape.grad (cutGraph D bdy) x i) q):
    HasDerivAt (fun s=>cutFlux D bdy (shift q i s) i)
      (AdS5CFT4.Moduli.Shape.grad (fun x=>clWeight x*AdS5CFT4.Moduli.Shape.grad (cutGraph D bdy) x i) q i) 0:=by
  apply (direction_grad J i).congr_of_eventuallyEq
  filter_upwards [near_positive q zp i] with s hs
  unfold cutFlux
  rw [frechet_cut_gradient hD bd B _ hs (H _ hs)]
theorem true_frechet_divergence {D:Set ℂ} {R:ℝ} (hD:MeasurableSet D) (bd:D⊆Metric.closedBall (0:ℂ) R)
    {bdy:ℂ→ℝ} (B:Continuous bdy) (q:World) (zp:0<q 0)
    (H:∀q:World,0<q 0→DifferentiableAt ℝ (cutGraph D bdy) q)
    (J:∀i:Fin 3,DifferentiableAt ℝ (fun x=>clWeight x*AdS5CFT4.Moduli.Shape.grad (cutGraph D bdy) x i) q):
    (∑i:Fin 3,AdS5CFT4.Moduli.Shape.grad (fun x=>clWeight x*AdS5CFT4.Moduli.Shape.grad (cutGraph D bdy) x i) q i)=0:=by
  let G(i:Fin 3):ℝ:=AdS5CFT4.Moduli.Shape.grad (fun x=>clWeight x*AdS5CFT4.Moduli.Shape.grad (cutGraph D bdy) x i) q i
  have A:= (weight_jet zp).fun_mul (cut_z_jets hD bd B (q 1) (q 2) zp).2
  have A':=A.comp_of_eq (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_add (q 0)) (by simp)
  have A0:G 0=(-3/(q 0)^4)*cutD D bdy (q 1) (q 2) (q 0) 0 0 1+
      weight (q 0)*cutDD D bdy (q 1) (q 2) (q 0) 0 0 1:=by
    have C:HasDerivAt (fun s=>cutFlux D bdy (shift q 0 s) 0)
        ((-3/(q 0)^4)*cutD D bdy (q 1) (q 2) (q 0) 0 0 1+
          weight (q 0)*cutDD D bdy (q 1) (q 2) (q 0) 0 0 1) 0:=by
      simpa [Function.comp_def,cutFlux,clWeight,cutGradient,shift,mul_comm,add_comm] using A'
    exact (flux_grad_match hD bd B q zp H 0 (J 0)).unique C
  have A1:G 1=weight (q 0)*cutDD D bdy (q 1) (q 2) (q 0) 1 0 0:=by
    have a:=((cut_u_jets hD bd B (q 1) (q 2) zp).2.const_mul (weight (q 0))).comp_of_eq (0:ℝ)
      ((hasDerivAt_id' (0:ℝ)).const_add (q 1)) (by simp)
    have C:HasDerivAt (fun s=>cutFlux D bdy (shift q 1 s) 1)
      (weight (q 0)*cutDD D bdy (q 1) (q 2) (q 0) 1 0 0) 0:=by
      simpa [Function.comp_def,cutFlux,clWeight,cutGradient,shift] using a
    exact (flux_grad_match hD bd B q zp H 1 (J 1)).unique C
  have A2:G 2=weight (q 0)*cutDD D bdy (q 1) (q 2) (q 0) 0 1 0:=by
    have a:=((cut_v_jets hD bd B (q 1) (q 2) zp).2.const_mul (weight (q 0))).comp_of_eq (0:ℝ)
      ((hasDerivAt_id' (0:ℝ)).const_add (q 2)) (by simp)
    have C:HasDerivAt (fun s=>cutFlux D bdy (shift q 2 s) 2)
      (weight (q 0)*cutDD D bdy (q 1) (q 2) (q 0) 0 1 0) 0:=by
      simpa [Function.comp_def,cutFlux,clWeight,cutGradient,shift] using a
    exact (flux_grad_match hD bd B q zp H 2 (J 2)).unique C
  change ∑i:Fin 3,G i=0
  rw [Fin.sum_univ_three,A0,A1,A2]
  have F:=cut_PDE hD bd B (q 1) (q 2) zp
  unfold Euler at F
  unfold weight
  field_simp [zp.ne'] at F ⊢
  linear_combination F
theorem actual_second_normal_zero_work {D:Set ℂ} {R L:ℝ} (hD:MeasurableSet D)
    (bd:D⊆Metric.closedBall (0:ℂ) R) (lp:0<L) {bdy:ℂ→ℝ} (B:Continuous bdy)
    {l u:World} (box:l≤u) (lp0:0<l 0) {test:World→ℝ}
    (anchored:AdS5CFT4.Moduli.Shape.anchored l u test (cutGraph D bdy) 0)
    (H:∀q:World,0<q 0→DifferentiableAt ℝ (cutGraph D bdy) q)
    (HC:AdS5CFT4.Moduli.Shape.regular (Icc l u) (cutGraph D bdy))
    (TC:AdS5CFT4.Moduli.Shape.regular (Icc l u) test)
    (J:∀q∈Icc l u,∀i:Fin 3,DifferentiableAt ℝ (fun x=>clWeight x*AdS5CFT4.Moduli.Shape.grad (cutGraph D bdy) x i) q):
    (∫q in Icc l u, -(L^3/(q 0)^3)*dot (cutGradient D bdy q) (fun i=>AdS5CFT4.Moduli.Shape.grad test q i))=0:=by
  have P(q:World)(hq:q∈Icc l u):0<q 0:=lp0.trans_le (hq.1 0)
  have W:ContinuousOn clWeight (Icc l u):=by
    unfold clWeight weight
    exact continuousOn_const.div ((continuous_apply (0:Fin 3)).continuousOn.pow 3)
      (fun q hq=>by change (q 0)^3≠0;exact pow_ne_zero _ (P q hq).ne')
  have E:=AdS5CFT4.Moduli.Shape.weak_work box clWeight (cutGraph D bdy) test 0 anchored HC TC W J
    (fun q hq=>true_frechet_divergence hD bd B q (P q hq) H (J q hq))
  rw [zero_mul] at E
  unfold AdS5CFT4.Moduli.Shape.energy at E
  have Eq:∀q∈Icc l u,-(L^3/(q 0)^3)*dot (cutGradient D bdy q) (fun i=>AdS5CFT4.Moduli.Shape.grad test q i)=
    (-L^3)*(clWeight q*AdS5CFT4.Moduli.Shape.dot (AdS5CFT4.Moduli.Shape.grad (cutGraph D bdy) q)
      (AdS5CFT4.Moduli.Shape.grad test q)):=by
    intro q hq
    have V:AdS5CFT4.Moduli.Shape.grad (cutGraph D bdy) q=cutGradient D bdy q:=by
      funext i;exact frechet_cut_gradient hD bd B q (P q hq) (H q (P q hq)) i
    rw [V]
    simp [dot,AdS5CFT4.Moduli.Shape.dot,Fin.sum_univ_three,clWeight,weight]
    ring
  rw [setIntegral_congr_fun measurableSet_Icc Eq,integral_const_mul,E,mul_zero]
theorem actual_integrated_local_variation {D:Set ℂ} {R L:ℝ} (hD:MeasurableSet D)
    (bd:D⊆Metric.closedBall (0:ℂ) R) (lp:0<L) {bdy:ℂ→ℝ} (B:Continuous bdy)
    {l u:World} (box:l≤u) (lp0:0<l 0) {test:World→ℝ}
    (anchored:AdS5CFT4.Moduli.Shape.anchored l u test (cutGraph D bdy) 0)
    (H:∀q:World,0<q 0→DifferentiableAt ℝ (cutGraph D bdy) q)
    (HC:AdS5CFT4.Moduli.Shape.regular (Icc l u) (cutGraph D bdy))
    (TC:AdS5CFT4.Moduli.Shape.regular (Icc l u) test)
    (J:∀q∈Icc l u,∀i:Fin 3,DifferentiableAt ℝ (fun x=>clWeight x*AdS5CFT4.Moduli.Shape.grad (cutGraph D bdy) x i) q):
    (∫q in Icc l u,deriv (fun s:ℝ=>physicalArea L (cutGraph D bdy) (fun x=>s*test x) q) 0)=0:=by
  have E(q:World)(hq:q∈Icc l u):deriv (fun s:ℝ=>physicalArea L (cutGraph D bdy) (fun x=>s*test x) q) 0=
      -(L^3/(q 0)^3)*dot (cutGradient D bdy q) (fun i=>AdS5CFT4.Moduli.Shape.grad test q i):=by
    have qp:0<q 0:=lp0.trans_le (hq.1 0)
    exact (actual_second_normal_variation lp qp (actual_cut_gradient hD bd B q qp) (direction_grad (TC.1 q hq))).deriv
  rw [setIntegral_congr_fun measurableSet_Icc E]
  exact actual_second_normal_zero_work hD bd lp B box lp0 anchored H HC TC J
#print axioms actual_integrated_local_variation
#print axioms frechet_cut_gradient
#print axioms true_frechet_divergence
#print axioms actual_second_normal_zero_work
end AdS5CFT4.Gauge.NullPlane

