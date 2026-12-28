import AdS5CFT4.Perturbative.OctagonTriangleMobius
/-! Actual projective positive Feynman-parameter pair kernel:
1/[(1+x+y)(xy+t(x+y))]. The first loop momentum/Feynman
parameter normalization is the standard scalar triangle input.
We independently integrate both positive rays and identify its
value with the measured one-dimensional UD period. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Octagon
open Real Set Filter MeasureTheory
open scoped Topology

def projectiveKernel(t x y:ℝ):ℝ:=1/((1+x+y)*(x*y+t*(x+y)))
def projectiveRay(t y:ℝ):ℝ:=log ((1+y)*(y+t)/(t*y))/(y^2+y+t)
def projectiveTriangle(t:ℝ):ℝ:=∫y in Ioi 0,∫x in Ioi 0,projectiveKernel t x y

theorem projective_kernel_eq(t x y:ℝ):projectiveKernel t x y=rayKernel (1+y) (t*y) (y+t) x:=by
  unfold projectiveKernel rayKernel
  congr 1
  ring

theorem projective_ray_integral(t y:ℝ)(T:0<t)(Y:0<y):
    (∫x in Ioi 0,projectiveKernel t x y)=projectiveRay t y:=by
  simp_rw [projective_kernel_eq]
  have A:=ray_integral (1+y) (t*y) (y+t) (by positivity) (by positivity) (by positivity)
    (by nlinarith)
  unfold projectiveRay
  rw [show (1+y)*(y+t)-t*y=y^2+y+t by ring] at A
  exact A

theorem projective_ray_L1(t y:ℝ)(T:0<t)(Y:0<y):
    IntegrableOn (fun x=>projectiveKernel t x y) (Ioi 0):=by
  simp_rw [projective_kernel_eq]
  exact ray_L1 (1+y) (t*y) (y+t) (by positivity) (by positivity) (by positivity) (by nlinarith)

def chart(u:ℝ):ℝ:=u/(1-u)

theorem chart_image:chart '' Ioo 0 1=Ioi 0:=by
  ext y;constructor
  · rintro ⟨u,U,rfl⟩
    unfold chart
    exact div_pos U.1 (sub_pos.mpr U.2)
  · intro Y
    have P:0<y:=Y
    refine ⟨y/(1+y),⟨by positivity,?_⟩,?_⟩
    · exact (div_lt_one (by positivity)).mpr (by linarith)
    · unfold chart
      field_simp [show 1-y/(1+y)≠0 by
        apply ne_of_gt
        exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))]
      ring

theorem chart_jet(u:ℝ)(U:u∈Ioo 0 1):
    HasDerivAt chart (1/(1-u)^2) u:=by
  have P:0<1-u:=sub_pos.mpr U.2
  have H:=(hasDerivAt_id u).div ((hasDerivAt_id u).const_sub 1) P.ne'
  convert H using 1
  · rfl
  · dsimp only [id_eq]
    congr 1
    ring

theorem chart_inj:InjOn chart (Ioo 0 1):=by
  intro u U v V H
  unfold chart at H
  have Q:0<1-u:=sub_pos.mpr U.2
  have R:0<1-v:=sub_pos.mpr V.2
  field_simp [Q.ne',R.ne'] at H
  linarith

theorem chart_den(t u:ℝ)(U:u∈Ioo 0 1):
    chart u^2+chart u+t=triDen t u/(1-u)^2:=by
  unfold chart triDen
  field_simp [(sub_pos.mpr U.2).ne']
  ring

theorem chart_log(t u:ℝ)(T:0<t)(U:u∈Ioo 0 1):
    log ((1+chart u)*(chart u+t)/(t*chart u))= -log (moeb t u)-log u:=by
  have A:=moebDen_pos t u T U
  have B:0<chart u:=div_pos U.1 (sub_pos.mpr U.2)
  have C:=moeb_mem t u T U
  have E:(1+chart u)*(chart u+t)/(t*chart u)=(moeb t u*u)⁻¹:=by
    unfold chart moeb moebDen
    field_simp [T.ne',U.1.ne',(sub_pos.mpr U.2).ne',show t+(1-t)*u≠0 from A.ne']
    ring
  rw [E,log_inv,log_mul C.1.ne' U.1.ne']
  ring

theorem projectiveJac(t u:ℝ)(T:0<t)(U:u∈Ioo 0 1):
    abs (1/(1-u)^2) • projectiveRay t (chart u)=
      duDensity 1 t u+(-log (moeb t u)/triDen t u):=by
  unfold projectiveRay
  rw [chart_log t u T U,chart_den t u U,abs_of_nonneg (by positivity),smul_eq_mul]
  unfold duDensity
  change _=(-log u)^1/triDen t u+-log (moeb t u)/triDen t u
  rw [pow_one]
  field_simp [(sub_pos.mpr U.2).ne',(triDen_pos t u T U.1).ne']
  ring

theorem projectiveRay_L1(t:ℝ)(T:0<t)(J:IntegrableOn (duDensity 1 t) (Ioo 0 1)):
    IntegrableOn (projectiveRay t) (Ioi 0):=by
  have H:=integrableOn_image_iff_integrableOn_abs_deriv_smul (s:=Ioo (0:ℝ) 1) (f:=chart)
    measurableSet_Ioo (fun u U=>(chart_jet u U).hasDerivWithinAt) chart_inj (projectiveRay t)
  rw [chart_image] at H
  apply H.mpr
  apply (J.add (moeb_log_L1 t T J)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u U
  exact (projectiveJac t u T U).symm

theorem projectiveTriangle_UD(t:ℝ)(T:0<t)(J:IntegrableOn (duDensity 1 t) (Ioo 0 1)):
    projectiveTriangle t=phi1 t:=by
  unfold projectiveTriangle
  rw [setIntegral_congr_fun (measurableSet_Ioi (a:=(0:ℝ))) (fun y Y=>projective_ray_integral t y T Y)]
  have A:=integral_image_eq_integral_abs_deriv_smul (s:=Ioo (0:ℝ) 1) (f:=chart)
    measurableSet_Ioo (fun u U=>(chart_jet u U).hasDerivWithinAt) chart_inj (projectiveRay t)
  rw [chart_image] at A
  rw [A,setIntegral_congr_fun measurableSet_Ioo (fun u U=>projectiveJac t u T U),integral_add J (moeb_log_L1 t T J),
    moeb_log_integral t T,phi1,duIntegral]
  ring

theorem physical_triangle(h:ℝ)(H:0<h):
    projectiveTriangle (massRatio h)=phi1 (massRatio h):=
  projectiveTriangle_UD _ (ratio_bounds h H).1 (duDensity_L1 1 h H)

#print axioms projectiveRay_L1
#print axioms physical_triangle
end AdS5CFT4.Perturbative.Octagon
