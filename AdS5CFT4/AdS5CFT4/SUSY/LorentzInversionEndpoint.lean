import AdS5CFT4.SUSY.LorentzInversionTransform

/-! The bare power kernel before its sine prefactor is not
Lebesgue integrable once the crossed external weight reaches
one. The original logit Jacobian maps its z→1 endpoint into
an infinite real tail on which the true positive Gauss kernel
is bounded BELOW by a positive constant. This is the precise
ordinary-integral boundary, not a chosen endpoint distribution. -/
noncomputable section
namespace AdS5CFT4.SUSY.LorentzInversion
open Real MeasureTheory Set Filter
open PositiveBlock

lemma tail_lower(k:ℕ){d x:ℝ}(hd:1≤d)(hx:0≤x):
 (1/2:ℝ)^(alpha k d)≤gaussDensity k (alpha k d) (beta d) x:=by
 have a0:0<alpha k d:=alpha_pos k (by linarith)
 have b0:beta d≤0:=by unfold beta;linarith
 have hZ:0<sigmoid x:=sigmoid_pos x
 have hq:0<1-sigmoid x:=sub_pos.mpr (sigmoid_lt_one x)
 have hhalf:(1/2:ℝ)≤sigmoid x:=by
  simpa using (sigmoid_strictMono.monotone hx)
 have A: (1/2:ℝ)^(alpha k d)≤(sigmoid x)^(alpha k d):=
  rpow_le_rpow (by norm_num) hhalf a0.le
 have B:1≤(1-sigmoid x)^(beta d):=
  one_le_rpow_of_pos_of_le_one_of_nonpos hq (by linarith) b0
 have C:1≤series (height k) (sigmoid x):=
  one_le_series (height_pos k) hZ.le (sigmoid_lt_one x)
 unfold gaussDensity rho
 calc
  _≤(sigmoid x)^(alpha k d):=A
  _≤(sigmoid x)^(alpha k d)*(1-sigmoid x)^(beta d):=
   le_mul_of_one_le_right (by positivity) B
  _≤_:=le_mul_of_one_le_right (by positivity) C

theorem raw_not_integrable(k:ℕ){d:ℝ}(hd:1≤d):
 ¬IntegrableOn (rawKernel k d) (Ioo (0:ℝ) 1):=by
 intro H
 have E:=integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
  (s:=Set.univ) MeasurableSet.univ (fun x _↦(hasDerivAt_sigmoid x).hasDerivWithinAt)
  (sigmoid_strictMono.monotone.monotoneOn Set.univ) (rawKernel k d)
 rw [Set.image_univ,range_sigmoid,integrableOn_univ] at E
 have I:Integrable (gaussDensity k (alpha k d) (beta d)):=by
  apply (E.mp H).congr
  filter_upwards with x
  exact logit_pull k d x
 let c:ℝ:=(1/2:ℝ)^(alpha k d)
 have cp:0<c:=by unfold c;positivity
 have C:IntegrableOn (fun _:ℝ=>c) (Ici (0:ℝ)):=by
  apply I.integrableOn.mono' (aestronglyMeasurable_const)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ici] with x hx
  rw [Real.norm_eq_abs,abs_of_pos cp]
  exact tail_lower k hd hx
 rw [integrableOn_const_iff] at C
 simpa [Real.volume_Ici,cp.ne'] using C

theorem integer_raw_not_integrable(k:ℕ):
 ¬IntegrableOn (rawKernel k 2) (Ioo (0:ℝ) 1):=raw_not_integrable k (by norm_num)

#print axioms tail_lower
#print axioms raw_not_integrable
#print axioms integer_raw_not_integrable
end AdS5CFT4.SUSY.LorentzInversion
