import AdS5CFT4.Perturbative.BFKLResolventEdge
import Mathlib.MeasureTheory.Integral.Prod

/-! Actual positive-real Mellin resolvent of the same forward
n=0 LL source. Source Eq9 at gap ∆=0, radial/angle prefactors
stripped, tested against a bounded L¹ measurable impact
continuous at zero. Genuine Laplace Fubini derivation, not
an independently assigned rational Gaussian pole. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge
open Real Filter MeasureTheory Set
open scoped Topology

def intercept(a:ℝ):ℝ:=a*(4*log 2)
def spinResolvent(A:ℝ→ℝ)(a e:ℝ):ℝ:=(∫ν:ℝ,A ν/(e+a*spectralDeficit ν))/(2*π)

theorem spin_res_L1 {A:ℝ→ℝ}(M:Measurable A)(I:Integrable A){a e:ℝ}(P:0<a)(E:0<e):
    Integrable (fun ν:ℝ=>A ν/(e+a*spectralDeficit ν)):=by
  apply (I.norm.const_mul e⁻¹).mono'
  · exact (M.div (measurable_const.add (measurable_const.mul spectral_deficit_meas))).aestronglyMeasurable
  · apply ae_of_all
    intro ν
    have J:e≤e+a*spectralDeficit ν:=by linarith [mul_nonneg P.le (deficit_nonneg ν)]
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_of_pos (E.trans_le J),←div_eq_inv_mul]
    exact div_le_div_of_nonneg_left (abs_nonneg _) E J

theorem spin_res_scaling(A:ℝ→ℝ){a:ℝ}(P:0<a)(e:ℝ):
    spinResolvent A a e=a⁻¹*actualResolvent A (e/a):=by
  unfold spinResolvent actualResolvent
  rw [←mul_div_assoc,←integral_const_mul]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro ν
  change A ν/(e+a*spectralDeficit ν)=a⁻¹*(A ν/(e/a+spectralDeficit ν))
  rw [show e/a+spectralDeficit ν=(e+a*spectralDeficit ν)/a by field_simp [P.ne']]
  rw [div_div_eq_mul_div,←mul_div_assoc]
  rw [show a⁻¹*(A ν*a)=A ν by field_simp [P.ne']]

theorem actual_spin_edge {A:ℝ→ℝ}(M:Measurable A)(I:Integrable A)(H:ContinuousAt A 0)
    {C:ℝ}(C0:0≤C)(B:∀ν,|A ν|≤C){a:ℝ}(P:0<a):
    Tendsto (fun e:ℝ=>sqrt e*spinResolvent A a e) (𝓝[>] 0)
      (𝓝 (A 0/(2*sqrt (a*diffusionConstant)))):=by
  have U:Tendsto (fun e:ℝ=>e/a) (𝓝[>] 0) (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using ((continuous_id.div_const a).tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds:𝓝[>] 0≤𝓝 (0:ℝ))
    · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e E
      exact div_pos E P
  have J:=((real_resolvent_edge M I H C0 B).comp U).const_mul (sqrt a)⁻¹
  have L:(sqrt a)⁻¹*(A 0/(2*sqrt diffusionConstant))=A 0/(2*sqrt (a*diffusionConstant)):=by
    rw [sqrt_mul P.le]
    ring
  rw [L] at J
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e E
  change (sqrt a)⁻¹*(sqrt (e/a)*actualResolvent A (e/a))=sqrt e*spinResolvent A a e
  rw [spin_res_scaling A P,sqrt_div E.le]
  have S:(sqrt a)^2=a:=sq_sqrt P.le
  have F:(sqrt a)⁻¹*(sqrt e/sqrt a)=sqrt e*a⁻¹:=by
    field_simp [(sqrt_pos.mpr P).ne',P.ne']
    rw [S]
    ring
  rw [←mul_assoc,F]
  ring

theorem actual_spin_edge_positive {A:ℝ→ℝ}(M:Measurable A)(I:Integrable A)(H:ContinuousAt A 0)
    {C:ℝ}(C0:0≤C)(B:∀ν,|A ν|≤C){a:ℝ}(P:0<a)(Z:0<A 0):
    ∀ᶠ e:ℝ in 𝓝[>] 0,0<spinResolvent A a e:=by
  have T:=actual_spin_edge M I H C0 B P
  have K:0<A 0/(2*sqrt (a*diffusionConstant)):=by positivity [diff_constant_pos]
  filter_upwards [T.eventually (Ioi_mem_nhds K)] with e E
  exact pos_of_mul_pos_right E (sqrt_nonneg _)

abbrev rapidityMeasure:Measure ℝ:=volume.restrict (Ioi 0)
def jointMellin(A:ℝ→ℝ)(a e:ℝ)(p:ℝ×ℝ):ℝ:=
  A p.1*exp (-(e+a*spectralDeficit p.1)*p.2)

theorem joint_mellin_L1 {A:ℝ→ℝ}(M:Measurable A)(I:Integrable A){a e:ℝ}(P:0<a)(E:0<e):
    Integrable (jointMellin A a e) (volume.prod rapidityMeasure):=by
  have K:Integrable (fun t:ℝ=>exp (-e*t)) rapidityMeasure:=integrableOn_exp_mul_Ioi (neg_lt_zero.mpr E) 0
  have J:Integrable (fun p:ℝ×ℝ=>‖A p.1‖*‖exp (-e*p.2)‖) (volume.prod rapidityMeasure):=I.norm.mul_prod K.norm
  have M0:Measurable (jointMellin A a e):=by
    unfold jointMellin
    exact (M.comp measurable_fst).mul (Real.continuous_exp.measurable.comp
      ((measurable_const.add (measurable_const.mul (spectral_deficit_meas.comp measurable_fst))).neg.mul measurable_snd))
  apply J.mono' M0.aestronglyMeasurable
  have E0:∀ᵐ p:ℝ×ℝ ∂volume.prod rapidityMeasure,p ∈ univ×ˢ Ioi (0:ℝ):=by
    unfold rapidityMeasure
    have V:=Measure.prod_restrict (μ:=(volume:Measure ℝ)) (ν:=(volume:Measure ℝ)) univ (Ioi 0)
    rw [Measure.restrict_univ] at V
    rw [V]
    exact ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)
  filter_upwards [E0] with p Q
  have T:0<p.2:=Q.2
  unfold jointMellin
  rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le,Real.norm_of_nonneg (exp_pos _).le]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply exp_le_exp.mpr
  nlinarith [mul_nonneg (mul_nonneg P.le (deficit_nonneg p.1)) T.le]

theorem actual_mellin_transform {A:ℝ→ℝ}(M:Measurable A)(I:Integrable A){a e:ℝ}(P:0<a)(E:0<e):
    (∫Y in Ioi (0:ℝ),exp (-(e+intercept a)*Y)*physicalForward A a Y 0)=spinResolvent A a e:=by
  unfold physicalForward spinResolvent
  have X:(fun Y:ℝ=>exp (-(e+intercept a)*Y)*((∫ν:ℝ,A ν*exp (a*Y*coeff (2*ν))*cos (0*ν))/(2*π)))=
    fun Y=>(1/(2*π))*(∫ν:ℝ,jointMellin A a e (ν,Y)):=by
    funext Y
    simp only [zero_mul,cos_zero,mul_one]
    rw [←mul_div_assoc,←integral_const_mul]
    have J:(fun ν:ℝ=>exp (-(e+intercept a)*Y)*(A ν*exp (a*Y*coeff (2*ν))))=
        fun ν=>jointMellin A a e (ν,Y):=by
      funext ν
      unfold jointMellin intercept spectralDeficit
      rw [show exp (-(e+a*(4*log 2))*Y)*(A ν*exp (a*Y*coeff (2*ν)))=
          A ν*(exp (-(e+a*(4*log 2))*Y)*exp (a*Y*coeff (2*ν))) by ring,←exp_add]
      congr 2
      ring
    rw [J]
    ring
  rw [X,integral_const_mul]
  rw [integral_integral_swap (f:=fun Y ν=>jointMellin A a e (ν,Y)) (joint_mellin_L1 M I P E).swap]
  have V:(fun ν:ℝ=>∫Y in Ioi (0:ℝ),jointMellin A a e (ν,Y))=fun ν=>A ν/(e+a*spectralDeficit ν):=by
    funext ν
    change (∫Y in Ioi (0:ℝ),A ν*exp (-(e+a*spectralDeficit ν)*Y))=A ν/(e+a*spectralDeficit ν)
    rw [integral_const_mul,integral_exp_mul_Ioi (by linarith [mul_nonneg P.le (deficit_nonneg ν)]:-(e+a*spectralDeficit ν)<0)]
    simp only [mul_zero,exp_zero,neg_div,div_neg,neg_neg]
    simp only [one_mul,div_eq_mul_inv]
  rw [V]
  ring

#print axioms actual_spin_edge
#print axioms actual_spin_edge_positive
#print axioms actual_mellin_transform
end AdS5CFT4.Perturbative.Regge
