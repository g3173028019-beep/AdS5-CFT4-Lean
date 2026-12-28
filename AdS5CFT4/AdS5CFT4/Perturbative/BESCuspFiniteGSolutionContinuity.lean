import AdS5CFT4.Perturbative.BESCuspFiniteGKernelContinuity
/-! Continuity of the genuine selected planar high-spin nonprotected
observable at every finite real coupling. Use the proved inverse norm
bound, strong parameter continuity on the fixed thermal Hilbert space,
and the true pointwise integral representative at the regular endpoint.
No analytic continuation to complex coupling or strong-g uniform limit. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option backward.isDefEq.respectTransparency false
def physicalH(g:ℝ):H:=BtoH (physicalQuotient g)
theorem physicalH_eq(g:ℝ):physicalH g+(4*g^2)•HOp (fullKernel g) (physicalH g)=weightedForcing g:=
  BCF_solution_lifts g (physicalQuotient g) (physicalQuotient_spec g)
theorem actual_H_cont(g:ℝ):Tendsto physicalH (𝓝 g) (𝓝 (physicalH g)):=by
  have C:Tendsto (fun a=>physicalH g+(4*a^2)•HOp (fullKernel a) (physicalH g)) (𝓝 g)
      (𝓝 (weightedForcing g)):=by
    rw [←physicalH_eq g]
    have T:Continuous (fun a:ℝ=>4*a^2):=by fun_prop
    exact tendsto_const_nhds.add (T.continuousAt.tendsto.smul (full_hilbert_param g (physicalH g)))
  have E:Tendsto (fun a=>weightedForcing a-(physicalH g+(4*a^2)•HOp (fullKernel a) (physicalH g))) (𝓝 g) (𝓝 0):=by
    simpa only [sub_self] using (forcing_param g).sub C
  have N:Tendsto (fun a=>2*‖weightedForcing a-(physicalH g+(4*a^2)•HOp (fullKernel a) (physicalH g))‖)
      (𝓝 g) (𝓝 0):=by simpa only [norm_zero,mul_zero] using E.norm.const_mul 2
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _ N
  apply Eventually.of_forall
  intro a
  have J:=full_resolvent_bound a (physicalH a-physicalH g)
  rw [map_sub,smul_sub] at J
  have K:physicalH a-physicalH g+((4*a^2)•HOp (fullKernel a) (physicalH a)-(4*a^2)•HOp (fullKernel a) (physicalH g))=
    weightedForcing a-(physicalH g+(4*a^2)•HOp (fullKernel a) (physicalH g)):=by
      rw [←physicalH_eq a];abel
  rwa [K] at J
theorem Happly_sub(k:Kernel)(f h:H)(t:ℝ):Happly k (f-h) t=Happly k f t-Happly k h t:=by
  exact congrArg (fun b:B=>b t) ((HtoBOp k).map_sub f h)
theorem moving_apply(g t:ℝ):
    Tendsto (fun a=>Happly (fullKernel a) (physicalH a) t) (𝓝 g)
      (𝓝 (Happly (fullKernel g) (physicalH g) t)):=by
  have A:Tendsto (fun a=>Happly (fullKernel a) (physicalH g) t) (𝓝 g)
      (𝓝 (Happly (fullKernel g) (physicalH g) t)):=
    Happly_param fullKernel g (localCap g) (physicalH g)
      (fun x y=>(Kfull_param x y).continuousAt.tendsto) (localCap_eventually g) t
  have N:Tendsto (fun a=>localCap g*massHalf*‖physicalH a-physicalH g‖) (𝓝 g) (𝓝 0):=by
    have E:=tendsto_iff_norm_sub_tendsto_zero.mp (actual_H_cont g)
    simpa only [mul_zero] using E.const_mul (localCap g*massHalf)
  have E:Tendsto (fun a=>Happly (fullKernel a) (physicalH a) t-Happly (fullKernel a) (physicalH g) t)
      (𝓝 g) (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    apply squeeze_zero' (Eventually.of_forall (fun _=>abs_nonneg _)) _ N
    filter_upwards [localCap_eventually g] with a C
    rw [←Happly_sub]
    exact (Happly_bound _ _ _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right C massHalf_nonneg) (norm_nonneg _))
  have D:=E.add A
  rw [zero_add] at D
  apply D.congr'
  exact Eventually.of_forall (fun a=>by ring)
theorem quotient_actual(g t:ℝ):physicalQuotient g t=Kfull g t 0-4*g^2*Happly (fullKernel g) (physicalH g) t:=by
  rw [physicalH,Happly_BCF]
  exact physicalQuotient_spec g t
theorem actual_quotient_cont(g t:ℝ):
    Tendsto (fun a=>physicalQuotient a t) (𝓝 g) (𝓝 (physicalQuotient g t)):=by
  simp_rw [quotient_actual]
  exact (Kfull_param t 0).continuousAt.tendsto.sub
    ((show Continuous (fun a:ℝ=>4*a^2) by fun_prop).continuousAt.tendsto.mul (moving_apply g t))
theorem actual_cusp_continuous:Continuous cusp:=by
  apply continuous_iff_continuousAt.mpr
  intro g
  unfold ContinuousAt cusp
  exact ((show Continuous (fun a:ℝ=>16*a^2) by fun_prop).continuousAt.tendsto.mul (actual_quotient_cont g 0))
end AdS5CFT4.Perturbative.BES.Cusp
#print axioms AdS5CFT4.Perturbative.BES.Cusp.actual_cusp_continuous
