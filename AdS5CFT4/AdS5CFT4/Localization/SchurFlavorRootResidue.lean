import AdS5CFT4.Localization.SchurFlavorGenericRoot
/-! # One root-system theorem for the scalar-pole residue
Given any finite positive-root labels with nonzero integer
characters on a rank-n torus, the actual normalized paired Schur
root contour has scalar-pole coefficient 1/W, W its positive
Weyl normalization. Both primitive and nonprimitive roots are
covered by the single genuine Fourier collision theorem. The
physical adjoint letter/root localization formula remains input.
-/
noncomputable section
open MeasureTheory Filter Real Finset
open scoped Topology
namespace AdS5CFT4.Localization.SchurFlavor
open SchurGas
variable {ι:Type*} {N:ℕ}
def genericLog (S:Finset ι)(a:ι→Fin N→ℤ)(q z:ℝ)(x:Fin N→ℝ):ℝ:=
    (N:ℝ)*regularLog q z 1+∑i∈S,2*regularLog q z (torusChar (a i) x)
def genericNormalized(S:Finset ι)(a:ι→Fin N→ℤ)(q z:ℝ)(x:Fin N→ℝ):ℝ:=
    Real.exp (genericLog S a q z x)*∏i∈S,rootRatio z (torusChar (a i) x)
def genericIndex(S:Finset ι)(a:ι→Fin N→ℤ)(W:ℕ)(q z:ℝ):ℝ:=
    ((1-z)^N)⁻¹*((W:ℝ)⁻¹*∫x:Fin N→ℝ,genericNormalized S a q z x ∂angles N)
theorem generic_log_meas(S:Finset ι)(a:ι→Fin N→ℤ)(q z:ℝ):Measurable (genericLog S a q z):=by
  unfold genericLog regularLog
  apply Measurable.add measurable_const
  apply Finset.measurable_sum
  intro i _
  apply measurable_const.mul
  apply Measurable.tsum
  intro n
  unfold regularTerm logFactor
  fun_prop
theorem generic_normalized_meas(S:Finset ι)(a:ι→Fin N→ℤ)(q z:ℝ):Measurable (genericNormalized S a q z):=by
  unfold genericNormalized
  apply (Real.measurable_exp.comp (generic_log_meas S a q z)).mul
  apply Finset.measurable_prod
  intro e _
  unfold rootRatio
  fun_prop
def genericUniform(S:Finset ι)(N:ℕ)(q r:ℝ):ℝ:=((N:ℝ)+2*S.card)*(∑'n,regularBound q r n)
theorem generic_normalized_bound(S:Finset ι)(a:ι→Fin N→ℤ){q r z:ℝ}(Q:0<q)(R:q<r)(Z:r≤z)(Z1:z<1)(x:Fin N→ℝ):
    ‖genericNormalized S a q z x‖≤Real.exp (genericUniform S N q r)*(r⁻¹)^S.card:=by
  have R0:0<r:=Q.trans R
  have Z0:0<z:=R0.trans_le Z
  have B(i:ι):0≤rootRatio z (torusChar (a i) x)∧rootRatio z (torusChar (a i) x)≤r⁻¹:=by
    obtain ⟨H,K⟩:=root_ratio_bound Z0 Z1 (torus_char_norm (a i) x)
    exact ⟨H,K.trans ((inv_le_inv₀ Z0 R0).mpr Z)⟩
  have C:genericLog S a q z x≤genericUniform S N q r:=by
    unfold genericLog genericUniform
    have A:=mul_le_mul_of_nonneg_left ((le_abs_self _).trans (regular_log_bound Q R Z Z1.le (w:=1) norm_one)) (show 0≤(N:ℝ) by positivity)
    have H:=sum_le_sum (s:=S) (fun i _↦mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (regular_log_bound Q R Z Z1.le (torus_char_norm (a i) x))) (by norm_num:0≤(2:ℝ)))
    simp [Finset.sum_const,nsmul_eq_mul] at H
    linarith
  unfold genericNormalized
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (prod_nonneg (fun i _↦(B i).1)))]
  refine mul_le_mul (Real.exp_le_exp.mpr C) ?_ (prod_nonneg (fun i _↦(B i).1)) (Real.exp_nonneg _)
  rw [←prod_const]
  exact Finset.prod_le_prod₀ (fun i _↦(B i).1) (fun i _↦(B i).2)
theorem generic_point_limit(S:Finset ι)(a:ι→Fin N→ℤ){q:ℝ}(Q:0<q)(Q1:q<1)(x:Fin N→ℝ)
    (H:∀i∈S,torusChar (a i) x≠1):
    Tendsto (fun z:ℝ↦genericNormalized S a q z x) (𝓝[<] 1) (𝓝 1):=by
  have A:=(regular_at_pole Q Q1 (w:=1) norm_one).const_mul (N:ℝ)
  have B:=tendsto_finsetSum S (fun i _↦(regular_at_pole Q Q1 (torus_char_norm (a i) x)).const_mul (2:ℝ))
  have C:Tendsto (fun z:ℝ↦genericLog S a q z x) (𝓝[<] 1) (𝓝 0):=by
    simpa only [genericLog,mul_zero,sum_const_zero,add_zero] using A.add B
  have E:=Real.continuous_exp.continuousAt.tendsto.comp C
  have F:=tendsto_finsetProd S (fun i I↦root_ratio_limit (H i I))
  simpa only [genericNormalized,Real.exp_zero,prod_const_one,mul_one,Function.comp_apply] using E.mul F
theorem generic_integral_pole(S:Finset ι)(a:ι→Fin N→ℤ)(A:∀i∈S,a i≠0){q:ℝ}(Q:0<q)(Q1:q<1):
    Tendsto (fun z:ℝ↦∫x:Fin N→ℝ,genericNormalized S a q z x ∂angles N) (𝓝[<] 1) (𝓝 1):=by
  classical
  let r:ℝ:=(q+1)/2
  have R:q<r:=by unfold r;linarith
  have R1:r<1:=by unfold r;linarith
  have J:∀ᵐx:Fin N→ℝ ∂angles N,∀i∈S,torusChar (a i) x≠1:=by
    letI:Fintype S:=Finset.fintypeCoeSort S
    have H(i:S):∀ᵐx:Fin N→ℝ ∂angles N,torusChar (a i) x≠1:=nonzero_character_ae (A i i.property)
    exact (ae_all_iff.2 H).mono (fun x h i I↦h ⟨i,I⟩)
  have H:Tendsto (fun z:ℝ↦∫x:Fin N→ℝ,genericNormalized S a q z x ∂angles N) (𝓝[<] 1)
      (𝓝 (∫_x:Fin N→ℝ,(1:ℝ) ∂angles N)):=by
    apply tendsto_integral_filter_of_norm_le_const
    · exact Eventually.of_forall (fun z↦(generic_normalized_meas S a q z).aestronglyMeasurable)
    · refine ⟨Real.exp (genericUniform S N q r)*(r⁻¹)^S.card,?_⟩
      filter_upwards [left_eventually R1,self_mem_nhdsWithin] with z Z Z1
      exact Eventually.of_forall (fun x↦generic_normalized_bound S a Q R Z.1 Z1 x)
    · exact J.mono (generic_point_limit S a Q Q1)
  simpa using H
theorem generic_residue(S:Finset ι)(a:ι→Fin N→ℤ)(A:∀i∈S,a i≠0){q:ℝ}(Q:0<q)(Q1:q<1)(W:ℕ):
    Tendsto (fun z:ℝ↦(1-z)^N*genericIndex S a W q z) (𝓝[<] 1) (𝓝 ((W:ℝ)⁻¹)):=by
  have H:=(generic_integral_pole S a A Q Q1).const_mul ((W:ℝ)⁻¹)
  simp only [mul_one] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with z Z
  unfold genericIndex
  rw [←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr (ne_of_gt (show z<1 from Z)))),one_mul]
#print axioms generic_integral_pole
#print axioms generic_residue
end AdS5CFT4.Localization.SchurFlavor
