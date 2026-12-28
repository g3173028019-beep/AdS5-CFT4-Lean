import AdS5CFT4.Protected.ScalarKLRetardedPoisson

/-! Reuse the already independently verified real affine
Poisson approximate identity from the spectral KL lane.
A genuinely continuous compact QSC cut density, extended
by zero, is a bounded measurable test at any interior
point. Bind the two real component results to its actual
complex Bochner integral. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Omega
open Complex Real Set Filter MeasureTheory
open AdS5CFT4.Protected.ScalarKL (poisson bounded_poisson_limit)
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def cutTest(a b:ℝ)(f:ℝ→ℝ):ℝ→ℝ:=(Icc a b).indicator f

theorem cutTest_meas(a b:ℝ)(f:ℝ→ℝ)(F:ContinuousOn f (Icc a b)):
    Measurable (cutTest a b f):=by
  classical
  unfold cutTest
  have J:(Icc a b).indicator f=(Icc a b).piecewise f (fun _=>0):=by
    funext y
    by_cases Y:y∈Icc a b <;>simp [Y]
  rw [J]
  exact F.measurable_piecewise continuous_const.continuousOn measurableSet_Icc

theorem cutTest_cont(a b x:ℝ)(X:x∈Ioo a b)(f:ℝ→ℝ)(F:ContinuousOn f (Icc a b)):
    ContinuousAt (cutTest a b f) x:=by
  have H:cutTest a b f=ᶠ[𝓝 x] f:=by
    filter_upwards [Ioo_mem_nhds X.1 X.2] with t T
    exact indicator_of_mem (show t∈Icc a b from ⟨T.1.le,T.2.le⟩) _
  exact (F.continuousAt (Icc_mem_nhds X.1 X.2)).congr_of_eventuallyEq H

theorem cutTest_bound(a b:ℝ)(f:ℝ→ℝ)(F:ContinuousOn f (Icc a b)):
    ∃M:ℝ,0≤M ∧ ∀y,‖cutTest a b f y‖≤M:=by
  obtain ⟨B,H⟩:=isCompact_Icc.exists_bound_of_continuousOn F
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro y
  by_cases Y:y∈Icc a b
  · rw [cutTest,indicator_of_mem Y]
    exact (H y Y).trans (le_max_left _ _)
  · simp [cutTest,Y]

theorem cutTest_integral(a b:ℝ)(f:ℝ→ℝ)(e s:ℝ):
    (∫y:ℝ,cutTest a b f y*poisson e (y-s))=
      ∫y in Icc a b,f y*poisson e (y-s):=by
  rw [←integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with y
  by_cases Y:y∈Icc a b
  · rw [cutTest,indicator_of_mem Y,indicator_of_mem Y]
  · simp [cutTest,Y]

theorem cut_poisson_real(a b x:ℝ)(X:x∈Ioo a b)(f:ℝ→ℝ)(F:ContinuousOn f (Icc a b)):
    Tendsto (fun e:ℝ=>∫y in Icc a b,f y*poisson e (y-x))
      (𝓝[>] 0) (𝓝 (π*f x)):=by
  obtain ⟨M,M0,H⟩:=cutTest_bound a b f F
  have E:=bounded_poisson_limit (cutTest a b f) x M (cutTest_meas a b f F) (cutTest_cont a b x X f F) M0 H
  rw [show cutTest a b f x=f x from indicator_of_mem (show x∈Icc a b from ⟨X.1.le,X.2.le⟩) _] at E
  simp only [cutTest_integral] at E
  exact E

theorem poisson_cont(e x:ℝ)(E:0<e):Continuous (fun y=>poisson e (y-x)):=by
  unfold poisson
  exact continuous_const.div (((continuous_id.sub continuous_const).pow 2).add continuous_const)
    (fun y=>(add_pos_of_nonneg_of_pos (sq_nonneg (y-x)) (sq_pos_of_pos E)).ne')

theorem complex_cut_components(a b x e:ℝ)(E:0<e)(f:ℝ→ℂ)(F:ContinuousOn f (Icc a b)):
    (∫y in Icc a b,f y*(poisson e (y-x):ℂ))=
      (↑(∫y in Icc a b,(f y).re*poisson e (y-x)):ℂ)+
      (↑(∫y in Icc a b,(f y).im*poisson e (y-x)):ℂ)*I:=by
  have C:Continuous (fun y:ℝ=>(poisson e (y-x):ℂ)):=
    Complex.continuous_ofReal.comp (poisson_cont e x E)
  have H:IntegrableOn (fun y:ℝ=>f y*(poisson e (y-x):ℂ)) (Icc a b):=
    (F.mul C.continuousOn).integrableOn_Icc
  have J:=setIntegral_re_add_im H
  simp only [RCLike.re_to_complex,RCLike.im_to_complex,RCLike.I_to_complex,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,sub_zero,add_zero] at J
  exact J.symm

theorem complex_cut_poisson(a b x:ℝ)(X:x∈Ioo a b)(f:ℝ→ℂ)(F:ContinuousOn f (Icc a b)):
    Tendsto (fun e:ℝ=>∫y in Icc a b,f y*(poisson e (y-x):ℂ))
      (𝓝[>] 0) (𝓝 ((π:ℂ)*f x)):=by
  have A:=cut_poisson_real a b x X (fun y=>(f y).re) (Complex.continuous_re.comp_continuousOn F)
  have B:=cut_poisson_real a b x X (fun y=>(f y).im) (Complex.continuous_im.comp_continuousOn F)
  have H:=A.ofReal.add (B.ofReal.mul_const I)
  have E:((π*(f x).re:ℝ):ℂ)+((π*(f x).im:ℝ):ℂ)*I=(π:ℂ)*f x:=by
    rw [Complex.ofReal_mul,Complex.ofReal_mul,mul_assoc,←mul_add,Complex.re_add_im]
  rw [E] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with e E
  exact (complex_cut_components a b x e E f F).symm

#print axioms cut_poisson_real
#print axioms complex_cut_poisson
end AdS5CFT4.Perturbative.QSC.Omega
