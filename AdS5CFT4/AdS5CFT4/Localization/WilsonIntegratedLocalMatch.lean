import AdS5CFT4.Localization.WilsonIntegratedLocalStrong
import AdS5CFT4.Localization.LatitudeBesselAngular
import AdS5CFT4.Localization.WilsonIntegratedStrongMeasure
/-! The actual matrix-model integrand in 2405.10862 Eq.(5.6)
with s=√λ and standard I0,I1 angular representatives. The
overall π factor of the convention in LatitudeBesselAngular
cancels in the original ratio. Prove the genuine integral
splitting, integrability of both terms, and strong leading
agreement with the separately checked position-space
integral. The localization/planar evaluation itself is the
specified physical input; no all-N or second strong order. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.WilsonIntegratedLocalStrong
open WilsonOrdinaryBessel LatitudeBesselAngular

def sourceKernel(s x:ℝ):ℝ:=
  s^2/(I 1 s)*(chiHalf (π*x/s)/x)*
    ((s*I 0 s*J1 x^2-x*I 1 s*J0 x*J1 x)/(x^2+s^2))
def sourceIntegral(s:ℝ):ℝ:=∫x in Ioi (0:ℝ),sourceKernel s x
lemma source_split{s x:ℝ}(S:0<s)(Q:I 1 s≠0)(X:0<x):
    sourceKernel s x/s=(I 0 s/I 1 s)*first s x-second s x:=by
  unfold sourceKernel first second normDensity
  field_simp [S.ne',Q,X.ne',show x^2+s^2≠0 by positivity]
  <;>ring
lemma I1_eventually_ne:∀ᶠ s:ℝ in atTop,I 1 s≠0:=by
  have H:∀ᶠs:ℝ in atTop,0<I 1 s/I 0 s:=(angle_ratio_base 1).eventually (lt_mem_nhds zero_lt_one)
  filter_upwards [eventually_ge_atTop (0:ℝ),H] with s S H
  exact ((div_pos_iff_of_pos_right (base_pos S)).mp H).ne'
lemma second_integrable{s:ℝ}(S:0<s):IntegrableOn (second s) (Ioi (0:ℝ)):=by
  have E:(fun u↦second s (s*u))=fun u↦s⁻¹*secondScaled s u:=by
    ext u
    unfold second secondScaled
    rw [show π*(s*u)/s=π*u by field_simp [S.ne'],
      show (s*u)^2+s^2=s^2*(1+u^2) by ring]
    field_simp [S.ne',show 1+u^2≠0 by positivity]
    <;>ring
  have H:IntegrableOn (fun u↦second s (s*u)) (Ioi (0:ℝ)):=by
    rw [E]
    exact (secondScaled_L1 s).const_mul _
  rw [integrableOn_Ioi_comp_mul_left_iff _ _ S,mul_zero] at H
  exact H
theorem normalized_source_L1{s:ℝ}(S:0<s)(Q:I 1 s≠0):
    IntegrableOn (fun x↦sourceKernel s x/s) (Ioi (0:ℝ)):=by
  have H:IntegrableOn (fun x↦(I 0 s/I 1 s)*first s x-second s x) (Ioi (0:ℝ)):=
    ((first_integrable S).const_mul _).sub (second_integrable S)
  exact H.congr_fun (fun x X↦(source_split S Q X).symm) measurableSet_Ioi
theorem source_actual{s:ℝ}(S:0<s)(Q:I 1 s≠0):
    sourceIntegral s/s=(I 0 s/I 1 s)*(∫x in Ioi (0:ℝ),first s x)-(∫x in Ioi (0:ℝ),second s x):=by
  unfold sourceIntegral
  rw [←integral_div]
  have E: (∫x in Ioi (0:ℝ),sourceKernel s x/s)=∫x in Ioi (0:ℝ),(I 0 s/I 1 s)*first s x-second s x:=by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x X
    exact source_split S Q X
  rw [E,integral_sub ((first_integrable S).const_mul _) (second_integrable S),integral_const_mul]
theorem actual_localization_leading:Tendsto (fun s:ℝ↦sourceIntegral s/s) atTop (𝓝 (1/2)):=by
  have H:=((fixed_ratio 0).mul first_limit).sub second_limit
  simp only [one_mul,sub_zero] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),I1_eventually_ne] with s S Q
  exact (source_actual S Q).symm
theorem original_strong_match:Tendsto (fun l:ℝ↦sourceIntegral (sqrt l)/sqrt l) atTop (𝓝 (1/2)):=by
  exact actual_localization_leading.comp tendsto_sqrt_atTop
/-- Two independently defined original measured observables have
the same leading asymptotic in their stated physical sector. -/
theorem two_measured_strong_match:
    Tendsto (fun l:ℝ↦(sourceIntegral (sqrt l)-
      (∫p:ℝ×ℝ,WilsonIntegratedStrong.weighted (sqrt l) p.1 p.2
        ∂(WilsonIntegratedStrong.rMeasure.prod WilsonIntegratedStrong.etaMeasure)))/sqrt l)
      atTop (𝓝 0):=by
  have H:=original_strong_match.sub_const (1/2:ℝ)
  simp only [sub_self] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with l L
  rw [WilsonIntegratedStrong.leading_integrated]
  field_simp [(sqrt_pos.mpr L).ne']
  <;>ring
#print axioms two_measured_strong_match
#print axioms normalized_source_L1
#print axioms original_strong_match
end AdS5CFT4.Localization.WilsonIntegratedLocalStrong
