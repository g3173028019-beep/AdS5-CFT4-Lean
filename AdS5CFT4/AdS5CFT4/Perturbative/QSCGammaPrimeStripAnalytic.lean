import AdS5CFT4.Perturbative.QSCGammaSymHolomorphic

/-! The original (unsubtracted) Γ′ digamma contour is itself
holomorphic throughout every open noninteger imaginary strip.
All its moving kernel arguments avoid *all* Gamma poles by
actual real cut geometry. The compact derivative theorem
supplies a genuine analytic contour, not mere formal recurrence. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.GammaPrime
open Complex Set Metric
open AdS5CFT4.Perturbative.QSC.Curvature (rapidity)
open AdS5CFT4.Perturbative.QSC.ShortCut (sourceSeries source_series_continuous)
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem imStrip_open(k:ℤ):IsOpen (imStrip k):=by
  change IsOpen ({z:ℂ|(k:ℝ)<z.im}∩{z:ℂ|z.im<(k:ℝ)+1})
  exact (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)

theorem digamma_strip_holomorphic{k:ℤ}{z:ℂ}(Z:z∈reStrip k):
    DifferentiableAt ℂ digamma z:=by
  have A:DifferentiableOn ℂ Gamma (reStrip k):=fun w W=>
    (differentiableAt_Gamma w (reStrip_noPole W)).differentiableWithinAt
  have B:AnalyticAt ℂ Gamma z:=A.analyticAt ((reStrip_open k).mem_nhds Z)
  unfold digamma logDeriv
  exact B.deriv.differentiableAt.div B.differentiableAt (Gamma_ne_zero (reStrip_noPole Z))

theorem kernel_strip_holomorphicAt{k:ℤ}{t:ℂ}(T:t∈imStrip k):
    DifferentiableAt ℂ kernel t:=by
  have DA:DifferentiableAt ℂ (fun v=>digamma (I*v+1)) t:=
    DifferentiableAt.comp (f:=fun v:ℂ=>I*v+1) (g:=digamma) t
      (digamma_strip_holomorphic (arg_plus_strip T)) (by fun_prop)
  have DB:DifferentiableAt ℂ (fun v=>digamma (-I*v)) t:=
    DifferentiableAt.comp (f:=fun v:ℂ=>-I*v) (g:=digamma) t
      (digamma_strip_holomorphic (arg_minus_strip T)) (by fun_prop)
  exact (DA.add DB).div_const _

theorem kernel_strip_analytic{k:ℤ}{t:ℂ}(T:t∈imStrip k):AnalyticAt ℂ kernel t:=
  (show DifferentiableOn ℂ kernel (imStrip k) from
    fun _ U=>(kernel_strip_holomorphicAt U).differentiableWithinAt).analyticAt
      ((imStrip_open k).mem_nhds T)

theorem shifted_strip_joint(g:ℝ)(x:ℂ)(r:ℝ)(k:ℤ)
    (L:(k:ℝ)<x.im-r)(R:x.im+r<(k:ℝ)+1)
    (p:ℂ × ℂ)(P:p∈safeDomain x r):
    p.1-rapidity g p.2∈imStrip k:=by
  have A:‖p.1-x‖≤r:=by simpa [mem_closedBall,dist_eq_norm] using P.1
  have B:=Complex.abs_im_le_norm (p.1-x)
  rw [Complex.sub_im] at B
  have J:=abs_le.mp (B.trans A)
  change (k:ℝ)<(p.1-rapidity g p.2).im ∧ (p.1-rapidity g p.2).im<(k:ℝ)+1
  rw [Complex.sub_im,circle_rapidity_real g P.2,sub_zero]
  constructor <;>linarith

/-- Actual compact signed-density regularity on selected strip. -/
theorem strip_joint_continuous(K:ℂ→ℂ)(k:ℤ)(H:ContinuousOn K (imStrip k))(g:ℝ)(x:ℂ)(r:ℝ)
    (L:(k:ℝ)<x.im-r)(R:x.im+r<(k:ℝ)+1)(c:ℕ→ℂ)(C:Summable fun n=>‖c n‖):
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
  exact ((H.comp A (shifted_strip_joint g x r k L R)).mul (continuous_snd.continuousOn.mul F)).mul J

theorem gammaPrime_strip_hasDerivAt(g:ℝ)(x:ℂ){k:ℤ}(X:x∈imStrip k)
    (c:ℕ→ℂ)(C:Summable fun n=>‖c n‖):
    HasDerivAt (fun u=>gammaPrime g u c) (∮ w in C(0,1),regDensity (deriv kernel) g x c w) x:=by
  have XL:(k:ℝ)<x.im:=X.1
  have XR:x.im<(k:ℝ)+1:=X.2
  let r:ℝ:=min (x.im-(k:ℝ)) ((k:ℝ)+1-x.im)/2
  have R:0<r:=div_pos (lt_min (sub_pos.mpr XL) (sub_pos.mpr XR)) (by norm_num)
  have L:(k:ℝ)<x.im-r:=by
    have A:=min_le_left (x.im-(k:ℝ)) ((k:ℝ)+1-x.im)
    dsimp [r]
    linarith
  have J:x.im+r<(k:ℝ)+1:=by
    have A:=min_le_right (x.im-(k:ℝ)) ((k:ℝ)+1-x.im)
    dsimp [r]
    linarith
  let f:=fun u w=>regDensity kernel g u c w
  let f':=fun u w=>regDensity (deriv kernel) g u c w
  have H:ContinuousOn (fun p:ℂ × ℂ=>f p.1 p.2) (closedBall x r ×ˢ sphere 0 1):=
    strip_joint_continuous _ k (fun _ T=>(kernel_strip_holomorphicAt T).continuousAt.continuousWithinAt) g x r L J c C
  have H':ContinuousOn (fun p:ℂ × ℂ=>f' p.1 p.2) (closedBall x r ×ˢ sphere 0 1):=
    strip_joint_continuous _ k (fun _ T=>(kernel_strip_analytic T).deriv.continuousAt.continuousWithinAt) g x r L J c C
  have D:∀u∈ball x r,∀w∈sphere (0:ℂ) 1,HasDerivAt (fun v=>f v w) (f' u w) u:=by
    intro u U w W
    have T:(u-rapidity g w)∈imStrip k:=shifted_strip_joint g x r k L J (u,w) ⟨ball_subset_closedBall U,W⟩
    exact regDensity_jet kernel g u c w (kernel_strip_holomorphicAt T)
  exact compact_circle_param_hasDerivAt f f' x r R H H' D

theorem gammaPrime_strip_holomorphic(g:ℝ)(k:ℤ)(c:ℕ→ℂ)(C:Summable fun n=>‖c n‖):
    DifferentiableOn ℂ (fun u=>gammaPrime g u c) (imStrip k):=
  fun x X=>(gammaPrime_strip_hasDerivAt g x X c C).differentiableAt.differentiableWithinAt

#print axioms gammaPrime_strip_hasDerivAt
#print axioms gammaPrime_strip_holomorphic
end AdS5CFT4.Perturbative.QSC.GammaPrime
