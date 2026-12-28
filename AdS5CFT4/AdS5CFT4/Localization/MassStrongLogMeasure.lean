import AdS5CFT4.Localization.MassStrongCurvatureLog
import AdS5CFT4.Localization.InverseGapEnergy
import AdS5CFT4.Localization.MassPairs
/-! A real L² majorant for the large-coupling logarithmic Cartan
insertion. The inverse-square gap singularity is integrable on the
genuine Gaussian/Weyl measure (prior polynomial Stein/gradient
identity); no artificial exclusion of the eigenvalue collisions. -/
noncomputable section
open Real Filter Set MeasureTheory Finset
open scoped Topology ENNReal
namespace AdS5CFT4.Localization.MassStrongCurvature
variable {N:ℕ}

theorem log_square_bound(z:ℝ): (log |z|)^2 ≤ z^2+(z⁻¹)^2:=by
  by_cases Z:z=0
  · simp [Z]
  have Z0:0 < |z|:=abs_pos.mpr Z
  by_cases R:1 ≤ |z|
  · have L:0≤log |z|:=log_nonneg R
    have U:log |z| ≤ |z|:=by linarith [log_le_sub_one_of_pos Z0]
    have V:=pow_le_pow_left₀ L U 2
    rw [sq_abs] at V
    exact V.trans (le_add_of_nonneg_right (sq_nonneg _))
  · have L:log |z|≤0:=log_nonpos Z0.le (le_of_not_ge R)
    have U:-(log |z|) ≤ |z|⁻¹:=by
      have M:=log_le_sub_one_of_pos (inv_pos.mpr Z0)
      rw [log_inv] at M
      linarith
    have V:=pow_le_pow_left₀ (neg_nonneg.mpr L) U 2
    rw [neg_sq,←abs_inv,sq_abs] at V
    exact V.trans (le_add_of_nonneg_left (sq_nonneg _))

theorem regular_weyl(N:ℕ):∀ᵐx:cartan N ∂weylMeasure N,Function.Injective x:=
  (withDensity_absolutelyContinuous _ _).ae_le (InverseGap.regular_ae N)

def gapMajor(x:cartan N):ℝ:=MassPairs.pair 2 x+∑i:Fin N,InverseGap.h x i

theorem gapMajor_sum(x:cartan N):gapMajor x=
    ∑p:Fin N×Fin N,((x p.1-x p.2)^2+((x p.1-x p.2)⁻¹)^2):=by
  simp [gapMajor,MassPairs.pair,InverseGap.h,InverseGap.r,Fintype.sum_prod_type,sum_add_distrib]

theorem gapMajor_nonneg(x:cartan N):0≤gapMajor x:=by
  rw [gapMajor_sum]
  exact sum_nonneg (fun p _=>by positivity)
theorem gapMajor_integrable(N:ℕ):Integrable (gapMajor (N:=N)) (weylMeasure N):=by
  have W:Measurable (weylWeight:cartan N→ℝ):=by
    rw [show (weylWeight:cartan N→ℝ)=(fun x=>(∏i:Fin N,∏j∈Finset.Ioi i,(x j-x i))^2) from funext weylWeight_differences]
    fun_prop
  have I:Integrable (fun x:cartan N=>∑i:Fin N,InverseGap.h x i) (weylMeasure N):=by
    rw [weylMeasure,integrable_withDensity_iff_integrable_smul₀'
      (f:=fun x:cartan N=>ENNReal.ofReal (weylWeight x)) (ENNReal.measurable_ofReal.comp W).aemeasurable (by simp)]
    refine (InverseGap.weighted_inverse_integrable N).congr (Eventually.of_forall (fun x=>?_))
    change weylWeight x*(∑i:Fin N,InverseGap.h x i) =
      (ENNReal.ofReal (weylWeight x)).toReal*(∑i:Fin N,InverseGap.h x i)
    rw [ENNReal.toReal_ofReal (show 0 ≤ weylWeight x from sq_nonneg _)]
  exact (MassPairs.int_pair N 2).add I

theorem mass_constant_integrable(N:ℕ)(c:ℝ):Integrable (fun _:cartan N=>c) (weylMeasure N):=by
  simpa only [zero_mul,exp_zero,mul_one] using (MassLinear.size_exp N 0).const_mul c

def relativePair(s:ℝ)(x:cartan N)(p:Fin N×Fin N):ℝ:=
  if p.1=p.2 then 0 else MassKernel.kernel (s*(x p.1-x p.2))-MassKernel.kernel s
def centeredInsertion(s:ℝ)(x:cartan N):ℝ:=∑p:Fin N×Fin N,relativePair s x p
def logInsertion(x:cartan N):ℝ:=∑p:Fin N×Fin N,2*log (|x p.1-x p.2|)
def varianceMajor(x:cartan N):ℝ:=(N:ℝ)^2*(16*Cbound)^2*gapMajor x

theorem relative_pair_measurable(s:ℝ)(p:Fin N×Fin N):Measurable (fun x:cartan N=>relativePair s x p):=by
  unfold relativePair
  split_ifs
  · exact measurable_const
  · have K:Continuous MassKernel.kernel:=continuous_iff_continuousAt.mpr (fun x=>(MassCurvature.dK x).continuousAt)
    fun_prop
theorem relative_measurable(s:ℝ):Measurable (centeredInsertion (N:=N) s):=
  Finset.measurable_sum _ (fun p _=>relative_pair_measurable s p)
theorem logInsertion_measurable:Measurable (logInsertion (N:=N)):=by
  unfold logInsertion
  apply Finset.measurable_sum;intro p _
  exact measurable_const.mul (Real.measurable_log.comp ((measurable_pi_apply p.1).sub (measurable_pi_apply p.2)).abs)

theorem varianceMajor_integrable(N:ℕ):Integrable (varianceMajor (N:=N)) (weylMeasure N):=
  (gapMajor_integrable N).const_mul _

theorem relative_pair_square(s:ℝ){x:cartan N}(H:Function.Injective x)(p:Fin N×Fin N):
    (relativePair s x p)^2≤(16*Cbound)^2*((x p.1-x p.2)^2+((x p.1-x p.2)⁻¹)^2):=by
  by_cases E:p.1=p.2
  · simp [relativePair,E]
  · have Z:x p.1-x p.2≠0:=sub_ne_zero.mpr (fun J=>E (H J))
    have B:=signed_gap_global s _ Z
    have T:=pow_le_pow_left₀ (abs_nonneg _) B 2
    rw [sq_abs,mul_pow,sq_abs] at T
    have B':(relativePair s x p)^2 ≤ (16*Cbound)^2*(log |x p.1-x p.2|)^2:=by
      simpa [relativePair,E] using T
    exact B'.trans (mul_le_mul_of_nonneg_left (log_square_bound _) (sq_nonneg _))

theorem rel_square_bound(s:ℝ){x:cartan N}(H:Function.Injective x):
    centeredInsertion s x ^2≤varianceMajor x:=by
  unfold centeredInsertion varianceMajor
  have M:=Finset.sum_mul_sq_le_sq_mul_sq (univ:Finset (Fin N×Fin N))
    (fun p=>relativePair s x p) (fun _=>(1:ℝ))
  simp only [mul_one,one_pow,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,mul_one] at M
  rw [gapMajor_sum]
  calc
    _≤(N:ℝ)^2*(∑p:Fin N×Fin N,(relativePair s x p)^2):=by simpa [pow_two,mul_comm] using M
    _≤(N:ℝ)^2*(∑p:Fin N×Fin N,(16*Cbound)^2*
        ((x p.1-x p.2)^2+((x p.1-x p.2)⁻¹)^2)):=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun p _=>relative_pair_square s H p)) (sq_nonneg _)
    _=_:=by rw [←mul_sum];ring

theorem rel_ae_limit(N:ℕ):∀ᵐx:cartan N ∂weylMeasure N,
    Tendsto (fun s:ℝ=>centeredInsertion s x) atTop (𝓝 (logInsertion x)):=by
  filter_upwards [regular_weyl N] with x H
  unfold centeredInsertion logInsertion
  apply tendsto_finsetSum
  intro p _
  by_cases E:p.1=p.2
  · simp [relativePair,E]
  · simpa [relativePair,E] using
      signed_gap_strong (x p.1-x p.2) (sub_ne_zero.mpr (fun J=>E (H J)))

#print axioms gapMajor_integrable
#print axioms rel_square_bound
#print axioms rel_ae_limit
end AdS5CFT4.Localization.MassStrongCurvature
