import AdS5CFT4.SUSY.ThermalMatsubaraKernel

/-! Literal Euclidean Fourier integral over the thermal
circle. The closed-strip positive Lehmann majorant
controls the transition sum and finite-time integral.
No assumption of a frequency gap is made. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalLehmann
open Real Complex Filter Set MeasureTheory
open scoped Topology

def matsubara(d:Data)(n:ℕ):ℂ:=
  ∫t in (0:ℝ)..d.beta,Complex.exp (Complex.I*(matsuFreq d n:ℂ)*(t:ℂ))*
      correlator d (-Complex.I*(t:ℂ))

lemma matsubara_integrand(d:Data)(n:ℕ)(t:ℝ):
    Complex.exp (Complex.I*(matsuFreq d n:ℂ)*(t:ℂ))*correlator d (-Complex.I*(t:ℂ))=
      ∑'p,matsuKernel d p n t:=by
  unfold correlator
  rw [←tsum_mul_left]
  exact tsum_congr (fun p=>(matsuKernel_read d p n t).symm)

lemma matsu_integrable(d:Data)(p:Pair)(n:ℕ):
    IntervalIntegrable (matsuKernel d p n) volume 0 d.beta:=
  (matsuKernel_continuous d p n).intervalIntegrable _ _

lemma matsu_integral_bound(d:Data)(p:Pair)(n:ℕ):
    (∫t in Ioc (0:ℝ) d.beta,‖matsuKernel d p n t‖)≤d.beta*major d p:=by
  have H:IntervalIntegrable (fun t=>‖matsuKernel d p n t‖) volume 0 d.beta:=
    (matsuKernel_continuous d p n).norm.intervalIntegrable _ _
  have J:=intervalIntegral.integral_mono_on d.beta_pos.le H
    (intervalIntegrable_const : IntervalIntegrable (fun _:ℝ=>major d p) volume 0 d.beta)
    (fun t ht=>matsuKernel_bound d p n ht)
  rw [intervalIntegral.integral_of_le d.beta_pos.le] at J
  simpa [intervalIntegral.integral_const] using J

theorem actual_matsubara_sum(d:Data)(n:ℕ):
    matsubara d n=∑'p,∫t in (0:ℝ)..d.beta,matsuKernel d p n t:=by
  unfold matsubara
  simp_rw [matsubara_integrand,intervalIntegral.integral_of_le d.beta_pos.le]
  have H(p:Pair):Integrable (matsuKernel d p n) (volume.restrict (Ioc (0:ℝ) d.beta)):=
    (matsu_integrable d p n).1
  exact (integral_tsum_of_summable_integral_norm H
    ((major_summable d).mul_left d.beta |>.of_nonneg_of_le
      (fun p=>integral_nonneg (fun _=>norm_nonneg _))
      (fun p=>matsu_integral_bound d p n))).symm

theorem actual_matsubara_nonzero(d:Data){n:ℕ}(N:0<n):
    matsubara d n= -retarded d (Complex.I*matsuFreq d n):=by
  rw [actual_matsubara_sum,actual_retarded_response d (by simpa [Complex.mul_im] using matsuFreq_pos d N),
    ←tsum_neg]
  exact tsum_congr (fun p=>actual_matsu_atom d p N)

def staticWeight(d:Data)(p:Pair):ℝ:=signedWeight d p/gap d p

lemma staticWeight_abs_bound(d:Data)(p:Pair):‖staticWeight d p‖≤d.beta*major d p:=by
  by_cases H:gap d p=0
  · simp [staticWeight,H,mul_nonneg d.beta_pos.le (major_nonneg d p)]
  · exact actual_static_weight_bound d p H

lemma staticWeight_summable(d:Data):Summable (fun p=>‖staticWeight d p‖):=
  ((major_summable d).mul_left d.beta).of_nonneg_of_le (fun _=>norm_nonneg _) (staticWeight_abs_bound d)

def equalGapWeight(d:Data)(p:Pair):ℝ:=if gap d p=0 then weight d p else 0

lemma equalGapWeight_summable(d:Data):Summable (equalGapWeight d):=
  (actual_weight_summable d).of_nonneg_of_le (fun p=>by unfold equalGapWeight;split <;>simp [weight_nonneg])
    (fun p=>by unfold equalGapWeight;split <;>simp [weight_nonneg])

lemma equalGapWeight_read(d:Data):∑'p,equalGapWeight d p=spectralMass d 0:=by
  unfold spectralMass
  change _=(∑'p:({p:Pair|gap d p=0}:Set Pair),weight d p.val)
  rw [tsum_subtype]
  exact tsum_congr (fun p=>rfl)

theorem actual_matsubara_static(d:Data):
    matsubara d 0=(∑'p,staticWeight d p:ℝ)+((d.beta*spectralMass d 0:ℝ):ℂ):=by
  rw [actual_matsubara_sum]
  have H(p:Pair):(∫t in (0:ℝ)..d.beta,matsuKernel d p 0 t)=
      (staticWeight d p:ℂ)+((d.beta*equalGapWeight d p:ℝ):ℂ):=by
    rw [actual_matsu_zero_atom]
    by_cases J:gap d p=0 <;>simp [equalGapWeight,staticWeight,J]
  simp_rw [H]
  simp_rw [←Complex.ofReal_add]
  rw [←Complex.ofReal_tsum]
  congr 1
  rw [(staticWeight_summable d).of_norm.tsum_add ((equalGapWeight_summable d).mul_left d.beta),
    tsum_mul_left,equalGapWeight_read]

#print axioms actual_matsubara_nonzero
#print axioms actual_matsubara_static
end AdS5CFT4.SUSY.ThermalLehmann
