import AdS5CFT4.Perturbative.QSCGammaPrimeCutKernel
import AdS5CFT4.Perturbative.CompactCircleParameter

/-! Actual continuous symmetric Γ convolution on the real cut.
Uniform continuity on a compact neighborhood times the physical
circle justifies the limit of the contour integral. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.GammaPrime
open Complex Set Metric Filter
open AdS5CFT4.Perturbative.QSC.Curvature (rapidity)
open AdS5CFT4.Perturbative.QSC.ShortCut (sourceSeries source_series_continuous)
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def symDensity(g:ℝ)(u:ℂ)(c:ℕ→ℂ)(w:ℂ):ℂ:=
  symKernel (u-rapidity g w)*(w*sourceSeries c w)*rapidJac g w

def symGamma(g:ℝ)(u:ℂ)(c:ℕ→ℂ):ℂ:=∮ w in C(0,1),symDensity g u c w

theorem rapidity_sphere_cont(g:ℝ):ContinuousOn (rapidity g) (sphere 0 1):=by
  intro w W
  have Wn:‖w‖=1:=by simpa [mem_sphere,dist_zero_right] using W
  have W0:w≠0:=norm_pos_iff.mp (by rw [Wn];norm_num)
  unfold rapidity
  exact (continuousAt_const.mul (continuousAt_id.add (continuousAt_id.inv₀ W0))).continuousWithinAt

theorem jac_sphere_cont(g:ℝ):ContinuousOn (rapidJac g) (sphere 0 1):=by
  intro w W
  have Wn:‖w‖=1:=by simpa [mem_sphere,dist_zero_right] using W
  have W0:w≠0:=norm_pos_iff.mp (by rw [Wn];norm_num)
  unfold rapidJac
  exact (continuousAt_const.mul (continuousAt_const.sub ((continuousAt_id.inv₀ W0).pow 2))).continuousWithinAt

def jointDomain(x:ℝ):Set (ℂ × ℂ):=closedBall (x:ℂ) (1/2) ×ˢ sphere 0 1

theorem joint_safe(g x:ℝ)(p:ℂ × ℂ)(P:p∈jointDomain x):
    p.1-rapidity g p.2∈safeStrip:=by
  have B:‖p.1-(x:ℂ)‖≤1/2:=by simpa [mem_closedBall,dist_eq_norm] using P.1
  have A:=Complex.abs_im_le_norm (p.1-(x:ℂ))
  change |(p.1-rapidity g p.2).im|<1
  rw [Complex.sub_im,circle_rapidity_real g P.2,sub_zero]
  simp only [Complex.sub_im,Complex.ofReal_im,sub_zero] at A
  linarith

theorem sym_joint_continuous(g x:ℝ)(c:ℕ→ℂ)(C:Summable fun k=>‖c k‖):
    ContinuousOn (fun p:ℂ × ℂ =>symDensity g p.1 c p.2) (jointDomain x):=by
  have S:MapsTo Prod.snd (jointDomain x) (sphere (0:ℂ) 1):=fun _ P=>P.2
  have R:ContinuousOn (fun p:ℂ × ℂ =>rapidity g p.2) (jointDomain x):=
    (rapidity_sphere_cont g).comp continuous_snd.continuousOn S
  have A:ContinuousOn (fun p:ℂ × ℂ =>p.1-rapidity g p.2) (jointDomain x):=
    continuous_fst.continuousOn.sub R
  have K:ContinuousOn symKernel safeStrip:=fun t T=>(sym_kernel_holomorphicAt T).continuousAt.continuousWithinAt
  have J:ContinuousOn (fun p:ℂ × ℂ =>rapidJac g p.2) (jointDomain x):=
    (jac_sphere_cont g).comp continuous_snd.continuousOn S
  have F:ContinuousOn (fun p:ℂ × ℂ =>sourceSeries c p.2) (jointDomain x):=
    (source_series_continuous c C).comp continuous_snd.continuousOn
      (fun p P=>sphere_subset_closedBall P.2)
  unfold symDensity
  exact ((K.comp A (joint_safe g x)).mul (continuous_snd.continuousOn.mul F)).mul J

theorem sym_density_fixed_cont(g x:ℝ)(c:ℕ→ℂ)(C:Summable fun k=>‖c k‖){u:ℂ}
    (U:u∈closedBall (x:ℂ) (1/2)):ContinuousOn (symDensity g u c) (sphere 0 1):=by
  have M:MapsTo (fun w:ℂ =>(u,w)) (sphere 0 1) (jointDomain x):=fun w W=>⟨U,W⟩
  have A:ContinuousOn (fun w:ℂ=>(u,w)) (sphere 0 1):=
    (show Continuous (fun w:ℂ=>(u,w)) by fun_prop).continuousOn
  change ContinuousOn ((fun p:ℂ × ℂ=>symDensity g p.1 c p.2) ∘ (fun w:ℂ=>(u,w))) (sphere 0 1)
  exact (sym_joint_continuous g x c C).comp A M

theorem sym_uniform(g x:ℝ)(c:ℕ→ℂ)(C:Summable fun k=>‖c k‖):
    TendstoUniformlyOn (fun u:ℂ=>symDensity g u c) (symDensity g (x:ℂ) c) (𝓝 (x:ℂ)) (sphere 0 1):=
  compact_circle_uniform (fun u w=>symDensity g u c w) (x:ℂ) (1/2) (by norm_num) (sym_joint_continuous g x c C)

theorem symGamma_continuous_real(g x:ℝ)(c:ℕ→ℂ)(C:Summable fun k=>‖c k‖):
    ContinuousAt (fun u=>symGamma g u c) (x:ℂ):=
  compact_circle_param_continuous (fun u w=>symDensity g u c w) (x:ℂ) (1/2) (by norm_num)
    (sym_joint_continuous g x c C)

#print axioms sym_uniform
#print axioms symGamma_continuous_real
end AdS5CFT4.Perturbative.QSC.GammaPrime
