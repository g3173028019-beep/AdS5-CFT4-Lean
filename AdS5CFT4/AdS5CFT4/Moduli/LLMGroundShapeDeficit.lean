import AdS5CFT4.Moduli.LLMGroundShapePhysical
import Mathlib.MeasureTheory.Measure.Real
/-! Quantitative shape stability of the actual centered classical
oscillator ground disk. With equal area, the missing black area a
costs at least a²/π in the genuine unnormalized second moment.
Proof by the union and intersection, whose optimum disks have
exactly displaced squared radii, not a guessed radial deformation. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.GroundShape
open Real Metric Set MeasureTheory

theorem disk_real_area {R:ℝ}(hr:0≤R):volume.real (ball (0:ℂ) R)=π*R^2:=by
  have H:=Superstar.actual_disk_area R hr
  simpa [setIntegral_const,smul_eq_mul] using H

theorem disk_volume_moment {R:ℝ}(hr:0≤R):moment (ball (0:ℂ) R)=(volume.real (ball (0:ℂ) R))^2/(2*π):=by
  rw [moment,Superstar.actual_disk_moment R hr,disk_real_area hr]
  field_simp [pi_ne_zero] <;>ring

theorem any_area_moment_bound {D:Set ℂ}(dm:MeasurableSet D)(df:volume D≠⊤)
    (m:IntegrableOn (fun p:ℂ=>‖p‖^2) D):(volume.real D)^2/(2*π)≤moment D:=by
  let r:=sqrt (volume.real D/π)
  have rp:0≤r:=sqrt_nonneg _
  have R:r^2=volume.real D/π:=sq_sqrt (by positivity)
  have ar:volume D=volume (ball (0:ℂ) r):=by
    symm
    rw [Complex.volume_ball,←ENNReal.ofReal_pow rp,R,ENNReal.coe_nnreal_eq NNReal.pi,NNReal.coe_real_pi,
      ←ENNReal.ofReal_mul (by positivity),div_mul_cancel₀ _ pi_ne_zero,Measure.real,ENNReal.ofReal_toReal df]
  have H:=moment_minimum dm m rp ar
  rw [disk_volume_moment rp,Measure.real,←ar] at H
  exact H

theorem moment_union_inter {A B:Set ℂ}(am:MeasurableSet A)(bm:MeasurableSet B)
    (a:IntegrableOn (fun p:ℂ=>‖p‖^2) A)(b:IntegrableOn (fun p:ℂ=>‖p‖^2) B):
    moment (A∪B)+moment (A∩B)=moment A+moment B:=by
  let f:ℂ→ℝ:=fun p=>‖p‖^2
  have I:IntegrableOn f (A∩B):=a.mono_set inter_subset_left
  have U:IntegrableOn f (A∪B):=a.union b
  have AI:Integrable (A.indicator f):=(integrable_indicator_iff am).mpr a
  have BI:Integrable (B.indicator f):=(integrable_indicator_iff bm).mpr b
  have II:Integrable ((A∩B).indicator f):=(integrable_indicator_iff (am.inter bm)).mpr I
  have UI:Integrable ((A∪B).indicator f):=(integrable_indicator_iff (am.union bm)).mpr U
  have E:(fun p=>(A∪B).indicator f p+(A∩B).indicator f p)=(fun p=>A.indicator f p+B.indicator f p):=by
    funext p;by_cases h:p∈A <;>by_cases e:p∈B <;>simp [h,e,Set.indicator]
  have H:=congrArg (fun g:ℂ→ℝ=>∫p,g p) E
  rw [integral_add UI II,integral_add AI BI,integral_indicator (am.union bm),integral_indicator (am.inter bm),
    integral_indicator am,integral_indicator bm] at H
  exact H

theorem quantitative_deficit {D:Set ℂ}(dm:MeasurableSet D)(m:IntegrableOn (fun p:ℂ=>‖p‖^2) D)
    {R:ℝ}(hr:0≤R)(area:volume D=volume (ball (0:ℂ) R)):
    (volume.real (ball (0:ℂ) R \ D))^2/π≤moment D-moment (ball 0 R):=by
  let B:=ball (0:ℂ) R
  have bm:MeasurableSet B:=measurableSet_ball
  have bi:=disk_second_integrable R
  have bf:volume B≠⊤:=measure_ball_lt_top.ne
  have df:volume D≠⊤:=area.trans_ne bf
  have uf:volume (D∪B)≠⊤:=((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨df.lt_top,bf.lt_top⟩)).ne
  have inf:volume (D∩B)≠⊤:=measure_ne_top_of_subset inter_subset_right bf
  have U:=any_area_moment_bound (dm.union bm) uf (m.union bi)
  have I:=any_area_moment_bound (dm.inter bm) inf (m.mono_set inter_subset_left)
  have H:=moment_union_inter dm bm m bi
  have A:=measureReal_union_add_inter (μ:=volume) (s:=D) bm df bf
  rw [show volume.real D=volume.real B by unfold Measure.real;rw [area]] at A
  have S:=measureReal_sdiff_add_inter (μ:=volume) (s:=B) dm bf
  rw [inter_comm] at S
  have M:moment B=(volume.real B)^2/(2*π):=disk_volume_moment hr
  calc
    _=((volume.real (D∪B))^2+(volume.real (D∩B))^2-2*(volume.real B)^2)/(2*π):=by
      rw [show volume.real (B\D)=volume.real B-volume.real (D∩B) by linarith]
      rw [show volume.real (D∪B)=2*volume.real B-volume.real (D∩B) by linarith]
      ring
    _≤moment (D∪B)+moment (D∩B)-2*moment B:=by
      rw [M,sub_div,add_div,mul_div_assoc]
      exact sub_le_sub_right (add_le_add U I) _
    _=_:=by linarith

#print axioms any_area_moment_bound
#print axioms quantitative_deficit
end AdS5CFT4.Moduli.LLM.GroundShape
