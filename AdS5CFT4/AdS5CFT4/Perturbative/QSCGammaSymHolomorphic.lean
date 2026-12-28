import AdS5CFT4.Perturbative.QSCGammaPrimeCutContinuous
import AdS5CFT4.Perturbative.CompactCircleDerivative

/-! Genuine complex differentiation of the actual symmetric
Gamma convolution throughout its safe strip. Compact contour
uniform derivative bounds follow from the real cut geometry
and actual analytic digamma, without an imposed source
regularity assumption on the positive-coupling family. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.GammaPrime
open Complex Set Metric
open AdS5CFT4.Perturbative.QSC.Curvature (rapidity)
open AdS5CFT4.Perturbative.QSC.ShortCut (sourceSeries source_series_continuous)
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem safeStrip_open:IsOpen safeStrip:=isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

theorem symKernel_analytic{t:ℂ}(T:t∈safeStrip):AnalyticAt ℂ symKernel t:=
  (show DifferentiableOn ℂ symKernel safeStrip from
      fun u U=>(sym_kernel_holomorphicAt U).differentiableWithinAt).analyticAt (safeStrip_open.mem_nhds T)

theorem symKernel_deriv_cont:ContinuousOn (deriv symKernel) safeStrip:=
  fun t T=>(symKernel_analytic T).deriv.continuousAt.continuousWithinAt

def regDensity(K:ℂ→ℂ)(g:ℝ)(u:ℂ)(c:ℕ→ℂ)(w:ℂ):ℂ:=
  K (u-rapidity g w)*(w*sourceSeries c w)*rapidJac g w

def safeDomain(x:ℂ)(r:ℝ):Set (ℂ × ℂ):=closedBall x r ×ˢ sphere 0 1

theorem safe_joint(g:ℝ)(x:ℂ)(r:ℝ)(R:r+|x.im|<1)(p:ℂ × ℂ)(P:p∈safeDomain x r):
    p.1-rapidity g p.2∈safeStrip:=by
  have B:‖p.1-x‖≤r:=by simpa [mem_closedBall,dist_eq_norm] using P.1
  have A:=Complex.abs_im_le_norm (p.1-x)
  change |(p.1-rapidity g p.2).im|<1
  rw [Complex.sub_im,circle_rapidity_real g P.2,sub_zero]
  have V:|p.1.im|≤|(p.1-x).im|+|x.im|:=by
    rw [show p.1.im=(p.1-x).im+x.im by simp [Complex.sub_im]]
    exact abs_add_le _ _
  linarith

theorem reg_joint_continuous(K:ℂ→ℂ)(H:ContinuousOn K safeStrip)(g:ℝ)(x:ℂ)(r:ℝ)
    (R:r+|x.im|<1)(c:ℕ→ℂ)(C:Summable fun k=>‖c k‖):
    ContinuousOn (fun p:ℂ × ℂ=>regDensity K g p.1 c p.2) (safeDomain x r):=by
  have S:MapsTo Prod.snd (safeDomain x r) (sphere (0:ℂ) 1):=fun _ P=>P.2
  have RR:ContinuousOn (fun p:ℂ × ℂ=>rapidity g p.2) (safeDomain x r):=
    (rapidity_sphere_cont g).comp continuous_snd.continuousOn S
  have A:ContinuousOn (fun p:ℂ × ℂ=>p.1-rapidity g p.2) (safeDomain x r):=
    continuous_fst.continuousOn.sub RR
  have J:ContinuousOn (fun p:ℂ × ℂ=>rapidJac g p.2) (safeDomain x r):=
    (jac_sphere_cont g).comp continuous_snd.continuousOn S
  have F:ContinuousOn (fun p:ℂ × ℂ=>sourceSeries c p.2) (safeDomain x r):=
    (source_series_continuous c C).comp continuous_snd.continuousOn (fun p P=>sphere_subset_closedBall P.2)
  unfold regDensity
  exact ((H.comp A (safe_joint g x r R)).mul (continuous_snd.continuousOn.mul F)).mul J

theorem shiftedTimes_jet(K:ℂ→ℂ)(u a b e:ℂ)
    (D:DifferentiableAt ℂ K (u-a)):
    HasDerivAt (fun v=>K (v-a)*b*e) (deriv K (u-a)*b*e) u:=by
  have A:HasDerivAt (fun v:ℂ=>v-a) 1 u:=by simpa using (hasDerivAt_id u).sub_const a
  have J:HasDerivAt K (deriv K (u-a)) (u-a):=D.hasDerivAt
  have H:HasDerivAt (K ∘ (fun v:ℂ=>v-a)) (deriv K (u-a)*1) u:=
    HasDerivAt.comp (h₂:=K) (h:=fun v:ℂ=>v-a) u J A
  have B:HasDerivAt (fun v=>K (v-a)) (deriv K (u-a)) u:=by
    simpa only [Function.comp_def,mul_one] using H
  exact (B.mul_const b).mul_const e

theorem regDensity_jet(K:ℂ→ℂ)(g:ℝ)(u:ℂ)(c:ℕ→ℂ)(w:ℂ)
    (D:DifferentiableAt ℂ K (u-rapidity g w)):
    HasDerivAt (fun v=>regDensity K g v c w) (regDensity (deriv K) g u c w) u:=
  shiftedTimes_jet K u (rapidity g w) (w*sourceSeries c w) (rapidJac g w) D

theorem symGamma_hasDerivAt(g:ℝ)(x:ℂ)(X:x∈safeStrip)(c:ℕ→ℂ)(C:Summable fun k=>‖c k‖):
    HasDerivAt (fun u=>symGamma g u c) (∮ w in C(0,1),regDensity (deriv symKernel) g x c w) x:=by
  let r:ℝ:=(1-|x.im|)/2
  have X':|x.im|<1:=X
  have R:0<r:=by unfold r;linarith
  have Q:r+|x.im|<1:=by unfold r;linarith
  let f:=fun u w=>regDensity symKernel g u c w
  let f':=fun u w=>regDensity (deriv symKernel) g u c w
  have H:ContinuousOn (fun p:ℂ × ℂ=>f p.1 p.2) (closedBall x r ×ˢ sphere 0 1):=
    reg_joint_continuous _ (fun t T=>(sym_kernel_holomorphicAt T).continuousAt.continuousWithinAt) g x r Q c C
  have H':ContinuousOn (fun p:ℂ × ℂ=>f' p.1 p.2) (closedBall x r ×ˢ sphere 0 1):=
    reg_joint_continuous _ symKernel_deriv_cont g x r Q c C
  have D:∀u∈ball x r,∀w∈sphere (0:ℂ) 1,HasDerivAt (fun v=>f v w) (f' u w) u:=by
    intro u U w W
    have T:(u-rapidity g w)∈safeStrip:=safe_joint g x r Q (u,w) ⟨ball_subset_closedBall U,W⟩
    exact regDensity_jet symKernel g u c w (sym_kernel_holomorphicAt T)
  exact compact_circle_param_hasDerivAt f f' x r R H H' D

theorem symGamma_holomorphic(g:ℝ)(c:ℕ→ℂ)(C:Summable fun k=>‖c k‖):
    DifferentiableOn ℂ (fun u=>symGamma g u c) safeStrip:=
  fun x X=>(symGamma_hasDerivAt g x X c C).differentiableAt.differentiableWithinAt

theorem symGamma_analytic(g:ℝ)(c:ℕ→ℂ)(C:Summable fun k=>‖c k‖){x:ℂ}(X:x∈safeStrip):
    AnalyticAt ℂ (fun u=>symGamma g u c) x:=
  (symGamma_holomorphic g c C).analyticAt (safeStrip_open.mem_nhds X)

#print axioms symGamma_hasDerivAt
#print axioms symGamma_analytic
end AdS5CFT4.Perturbative.QSC.GammaPrime
