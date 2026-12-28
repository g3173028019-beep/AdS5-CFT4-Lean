import AdS5CFT4.Moduli.ShapePlaneRemainder
/-! The radial answer is for an arbitrary bounded angular average with
a genuine local Taylor estimate. No UV polynomial is added to the
answer after extracting the off-diagonal kernel. -/
noncomputable section
namespace AdS5CFT4.Moduli.Shape
open Real Filter Set MeasureTheory
open scoped Topology
def sphereRead(z:ℝ)(f:ℝ→ℝ):ℝ:=∫r in Ioi 0,shell z r*f r
theorem split_response {z:ℝ}(zp:0<z)(f:ℝ→ℝ)(fm:Measurable f)(M:ℝ)(bd:∀r,|f r|≤M)(a b d:ℝ):
    sphereRead z f-2*b/z^2=d*quartMass z+∫r in Ioi 0,shell z r*residual f a b d r:=by
  have sc:Continuous (shell z):=by unfold shell;fun_prop (disch:= first | positivity | intro x;positivity)
  have si:=shell_int zp
  have full:IntegrableOn (fun r=>shell z r*f r) (Ioi 0):=by
    apply ((si.norm).const_mul M).mono' ((sc.measurable.mul fm).aestronglyMeasurable)
    filter_upwards with r;change ‖shell z r*f r‖≤M*‖shell z r‖
    simp only [Real.norm_eq_abs,abs_mul];simpa [mul_comm] using mul_le_mul_of_nonneg_left (bd r) (abs_nonneg (shell z r))
  have fc:Continuous (fun r:ℝ=>shell z r*r^4):=sc.mul (continuous_id.pow 4)
  have compactI:IntegrableOn (fun r:ℝ=>shell z r*r^4) (Ioc 0 1):=(fc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have ident: (fun r=>shell z r*fourthCut r)=(Ioc (0:ℝ) 1).indicator (fun r=>shell z r*r^4):=by
    funext r;by_cases e:r∈Ioc (0:ℝ) 1 <;> simp [fourthCut,e]
  have ic:IntegrableOn (fun r=>shell z r*fourthCut r) (Ioi 0):=by rw [ident];exact (compactI.integrable_indicator measurableSet_Ioc).integrableOn
  have cM:(∫r in Ioi 0,shell z r*fourthCut r)=quartMass z:=by
    rw [ident,integral_indicator measurableSet_Ioc,Measure.restrict_restrict_of_subset (show Ioc (0:ℝ) 1⊆Ioi 0 from fun x hx=>hx.1),
      quartMass,intervalIntegral.integral_of_le zero_le_one]
  have j1:IntegrableOn (fun r=>shell z r*f r-a*shell z r) (Ioi 0):=full.sub (si.const_mul a)
  have j2:IntegrableOn (fun r=>shell z r*f r-a*shell z r-b*(shell z r*r^2)) (Ioi 0):=j1.sub ((second_int zp).const_mul b)
  have diff:(fun r=>shell z r*residual f a b d r)=fun r=>shell z r*f r-a*shell z r-b*(shell z r*r^2)-d*(shell z r*fourthCut r):=by
    funext r;unfold residual;ring
  rw [diff,integral_sub j2 (ic.const_mul d),integral_sub j1 ((second_int zp).const_mul b),
    integral_sub full (si.const_mul a),integral_const_mul,integral_const_mul,integral_const_mul,mass_zero zp,second_moment zp,cM,sphereRead];ring
theorem radial_universal (f:ℝ→ℝ)(fm:Measurable f)(a b d M C:ℝ)(bounded:∀r,|f r|≤M)
    (local5:∀r∈Ioc (0:ℝ) 1,|f r-a-b*r^2-d*r^4|≤C*r^5):
    Tendsto (fun z=>(sphereRead z f-2*b/z^2)/(-log z)) (𝓝[>] 0) (𝓝 (16*d)):=by
  obtain ⟨B,bp,h⟩:=envelope_from_taylor f a b d M C bounded local5
  let E:=fun z=>∫r in Ioi 0,shell z r*residual f a b d r
  let K:=∫r in Ioi (0:ℝ),40*B*(1+r^2)⁻¹
  have rem:Tendsto (fun z=> E z/(-log z)) (𝓝[>] 0) (𝓝 0):=by
    apply squeeze_zero_norm' _ (show Tendsto (fun z=>K/(-log z)) _ (𝓝 0) from tendsto_const_nhds.div_atTop (tendsto_neg_atTop_iff.mpr tendsto_log_nhdsGT_zero))
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with z (zp:0<z) (lt:z<1)
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (neg_pos.mpr (log_neg zp lt))]
    exact div_le_div_of_nonneg_right (remainder_bound f a b d B bp h zp) (neg_nonneg.mpr (log_neg zp lt).le)
  have ans:=(quart_log.const_mul d).add rem
  rw [add_zero,mul_comm d] at ans
  apply ans.congr';filter_upwards [self_mem_nhdsWithin] with z (zp:0<z)
  rw [split_response zp f fm M bounded];dsimp only [E];ring
#print axioms split_response
#print axioms radial_universal
end AdS5CFT4.Moduli.Shape
