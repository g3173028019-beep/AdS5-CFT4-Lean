import AdS5CFT4.Localization.WilsonBoundaryPhysicalWeight
import AdS5CFT4.Localization.CurvatureNotebookScaledFourier
/-! Actual moving exterior-circle boundary limit. Subtracting the
constant value at the approaching pole is exact because the exterior
Cauchy integral of a constant vanishes. The uniform chord-Lipschitz
bound then removes the moving singularity across the entire measure. -/
noncomputable section
open Real Complex Set MeasureTheory Filter
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.BoundaryDressing
open CurvatureContour (z zinv z_ne z_cont circle_int char_pow_nat w)
open CuspLaurent (char char_zero char_norm)
open CurvatureNotebookBessel (generic_mode_int)
open SchurGas (circle circle_mass)

def kernelExt(x:ℂ)(t:ℝ):ℂ:=z t/(x-z t)

lemma kernel_zero{x:ℂ}(X:1<‖x‖):(∫t,kernelExt x t ∂circle)=0:=by
  have N:x≠0:=by intro Z;rw [Z,norm_zero] at X;linarith
  have Q:‖x⁻¹‖<1:=by rw [norm_inv,←one_div];exact (div_lt_one (zero_lt_one.trans X)).2 X
  let c:ℕ→ℂ:=fun n=>x⁻¹^(n+1)
  have S:Summable (fun n=>‖c n‖):=by
    simp only [c,norm_pow]
    exact (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (norm_nonneg _) Q)
  have E(t:ℝ):kernelExt x t=∑'n:ℕ,c n*char ((n:ℤ)+1) t:=by
    let v:=z t/x
    have H:‖v‖<1:=by unfold v;rw [norm_div,z_norm];exact (div_lt_one (zero_lt_one.trans X)).2 X
    have R:1-v≠0:=by
      intro U
      have J:=congrArg norm (sub_eq_zero.mp U)
      rw [norm_one] at J
      linarith
    have J:(∑'n:ℕ,c n*char ((n:ℤ)+1) t)=∑'n:ℕ,v^(n+1):=by
      apply tsum_congr
      intro n
      unfold c v z
      rw [div_pow,div_eq_mul_inv,inv_pow,char_pow_nat]
      push_cast
      ring
    rw [J]
    simp_rw [pow_succ]
    rw [tsum_mul_right,tsum_geometric_of_norm_lt_one H]
    unfold kernelExt v
    field_simp [N,offCircle X.ne' t,R]
  have H:=generic_mode_int c S 0 (fun n=>(n:ℤ)+1)
  simp only [char_zero,one_mul,zero_add] at H
  have J(n:ℕ):(n:ℤ)+1≠0:=by omega
  simp [J] at H
  simp_rw [E]
  exact H

def radialX(r s:ℝ):ℂ:=(r:ℂ)*z s
def subPhys(g r s t:ℝ):ℂ:=kernelExt (radialX r s) t*((physWeight g t-physWeight g s):ℂ)
def limPhys(s t:ℝ):ℂ:=kernelExt (z s) t*((physLimit t-physLimit s):ℂ)

lemma radial_norm{r:ℝ}(R:0≤r)(s:ℝ):‖radialX r s‖=r:=by unfold radialX;rw [norm_mul,z_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg R]
lemma radial_distance_sq(r s t:ℝ):
    ‖radialX r s-z t‖^2=r*‖z s-z t‖^2+(r-1)^2:=by
  have H:((z s).re)^2+((z s).im)^2=1:=by
    have U:=Complex.sq_norm (z s)
    rw [z_norm,Complex.normSq_apply] at U
    nlinarith
  have J:((z t).re)^2+((z t).im)^2=1:=by
    have U:=Complex.sq_norm (z t)
    rw [z_norm,Complex.normSq_apply] at U
    nlinarith
  simp only [radialX,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,zero_mul,add_zero,zero_add]
  linear_combination (r^2-r)*H+(1-r)*J

lemma radial_distance{r:ℝ}(R:1≤r)(s t:ℝ):‖z s-z t‖≤‖radialX r s-z t‖:=by
  have H:=radial_distance_sq r s t
  have J:=mul_nonneg (sub_nonneg.mpr R) (sq_nonneg ‖z s-z t‖)
  have L:‖z s-z t‖^2≤‖radialX r s-z t‖^2:=by nlinarith [sq_nonneg (r-1)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 L

lemma subPhys_bound{g r:ℝ}(G:0<g)(R:1<r)(s t:ℝ):
    ‖subPhys g r s t‖≤4*π:=by
  have X:1<‖radialX r s‖:=by rw [radial_norm (zero_lt_one.trans R).le];exact R
  have N:0<‖radialX r s-z t‖:=norm_pos_iff.mpr (offCircle X.ne' t)
  have J:|physWeight g t-physWeight g s|≤4*π*‖radialX r s-z t‖:=by
    have H:=physWeight_lip G t s
    rw [norm_sub_rev (z t) (z s)] at H
    exact H.trans (mul_le_mul_of_nonneg_left (radial_distance R.le s t) (by positivity))
  unfold subPhys kernelExt
  rw [norm_mul,norm_div,z_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,one_div,←div_eq_inv_mul]
  exact (div_le_iff₀ N).2 J

lemma subPhys_point(s t:ℝ)(r:ℝ→ℝ)
    (R:Tendsto r atTop (𝓝 1))(R1:∀ᶠ g in atTop,1<r g):
    Tendsto (fun g=>subPhys g (r g) s t) atTop (𝓝 (limPhys s t)):=by
  by_cases H:z s=z t
  · have J:limPhys s t=0:=by simp [limPhys,physLimit,H]
    rw [J]
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall (fun g=>by
      have E:physWeight g t=physWeight g s:=by unfold physWeight logReal;rw [w_re_z,w_re_z,H]
      simp [subPhys,E])
  · have D:Tendsto (fun g=>radialX (r g) s-z t) atTop (𝓝 (z s-z t)):=by
      have U:=Complex.continuous_ofReal.continuousAt.tendsto.comp R
      have V:=U.mul_const (z s)
      have W:=V.sub_const (z t)
      simpa [radialX] using W
    have N:Tendsto (fun _:ℝ=>z t) atTop (𝓝 (z t)):=tendsto_const_nhds
    have K:=N.div D (sub_ne_zero.mpr H)
    have C:=Complex.continuous_ofReal.continuousAt.tendsto.comp ((physWeight_point t).sub (physWeight_point s))
    change Tendsto (fun g:ℝ=>((physWeight g t-physWeight g s:ℝ):ℂ)) atTop (𝓝 ((physLimit t-physLimit s:ℝ):ℂ)) at C
    have C':Tendsto (fun g:ℝ=>(physWeight g t:ℂ)-(physWeight g s:ℂ)) atTop (𝓝 ((physLimit t:ℂ)-(physLimit s:ℂ))):=by simpa only [Function.comp_apply,Complex.ofReal_sub] using C
    exact K.mul C'

lemma subPhys_meas(g r s:ℝ):Measurable (subPhys g r s):=by
  have Q:Measurable (physWeight g):=by
    unfold physWeight logReal
    have C:Continuous (fun t=>2*π*g*(w t).re):=continuous_const.mul (Complex.continuous_re.comp CurvatureContour.w_cont)
    exact ((((sinhc_cont.comp C).log (fun t=>(BoundaryFlavor.sinhc_pos _).ne')).div_const g)).measurable
  have T:Measurable (fun t:ℝ=>(physWeight g t:ℂ)):=Complex.continuous_ofReal.measurable.comp Q
  unfold subPhys kernelExt
  exact (z_cont.measurable.div (measurable_const.sub z_cont.measurable)).mul (T.sub measurable_const)

lemma subPhys_binding{g r:ℝ}(G:0<g)(R:1<r)(s:ℝ):
    (∫t,subPhys g r s t ∂circle)=P g (radialX r s)/(g:ℂ):=by
  have X:1<‖radialX r s‖:=by rw [radial_norm (zero_lt_one.trans R).le];exact R
  have C:Continuous (kernelExt (radialX r s)):=
    z_cont.div (continuous_const.sub z_cont) (offCircle X.ne')
  have LI:Integrable (fun t=>density g (radialX r s) t/(g:ℂ)) circle:=(density_int g X.ne').div_const _
  have M:Integrable (fun t=>kernelExt (radialX r s) t*(physWeight g s:ℂ)) circle:=(circle_int _ C).mul_const _
  have E(t:ℝ):subPhys g r s t=density g (radialX r s) t/(g:ℂ)-kernelExt (radialX r s) t*(physWeight g s:ℂ):=by
    unfold subPhys density kernelExt L physWeight
    push_cast
    ring
  simp_rw [E]
  rw [integral_sub LI M,integral_div,integral_mul_const,kernel_zero X,zero_mul,sub_zero,P]

theorem actual_moving_limit(s:ℝ)(r:ℝ→ℝ)(R:Tendsto r atTop (𝓝 1))
    (R1:∀ᶠ g in atTop,1<r g):
    Tendsto (fun g=>P g (radialX (r g) s)/(g:ℂ)) atTop (𝓝 (∫t,limPhys s t ∂circle)):=by
  have H:Tendsto (fun g=>∫t,subPhys g (r g) s t ∂circle) atTop (𝓝 (∫t,limPhys s t ∂circle)):=by
    apply tendsto_integral_filter_of_dominated_convergence (bound:=fun _:ℝ=>4*π)
    · exact Eventually.of_forall (fun g=>(subPhys_meas g (r g) s).aestronglyMeasurable)
    · filter_upwards [eventually_gt_atTop (0:ℝ),R1] with g G U
      exact Eventually.of_forall (fun t=>subPhys_bound G U s t)
    · exact integrable_const _
    · exact Eventually.of_forall (fun t=>subPhys_point s t r R R1)
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),R1] with g G U
  exact subPhys_binding G U s

#print axioms kernel_zero
#print axioms actual_moving_limit
end AdS5CFT4.Localization.BoundaryDressing
