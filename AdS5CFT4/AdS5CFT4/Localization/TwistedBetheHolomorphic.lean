import AdS5CFT4.Localization.TwistedBetheTheta
import Mathlib.NumberTheory.ModularForms.DedekindEta
/-! Actual holomorphic q-product factors, not formal log
differentiation of an infinite product. On every compact set of
the fugacity plane there is a common geometric majorant. Thus
the fixed-q Pochhammer is entire and the true theta physical
additive functions are entire for Imτ>0. -/
noncomputable section
open Complex Filter Set
namespace AdS5CFT4.Localization.TwistedBethe
open DefectIndexTheta
theorem poch_locally {q:ℂ}(Q:‖q‖<1):
    MultipliableLocallyUniformlyOn (fun n:ℕ↦fun z:ℂ↦1-z*q^n) univ:=by
  use fun z↦poch q z
  unfold poch
  simp_rw [sub_eq_add_neg]
  apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
  intro K _ C
  rcases K.eq_empty_or_nonempty with Z|Z
  · simpa [hasProdUniformlyOn_iff_tendstoUniformlyOn,Z] using tendstoUniformlyOn_empty
  · obtain ⟨z₀, hz₀, _, HB⟩ := C.exists_sSup_image_eq_and_ge Z
      (show ContinuousOn (fun z:ℂ↦‖z‖) K by fun_prop)
    refine ((summable_geometric_of_lt_one (norm_nonneg q) Q).mul_left ‖z₀‖).hasProdUniformlyOn_nat_one_add
      C (.of_forall fun n z hz ↦ ?_) (fun _↦by fun_prop)
    rw [norm_neg,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_right (HB z hz) (pow_nonneg (norm_nonneg _) _)
theorem poch_holo {q:ℂ}(Q:‖q‖<1):Differentiable ℂ (poch q):=by
  rw [←differentiableOn_univ]
  exact (poch_locally Q).hasProdLocallyUniformlyOn.differentiableOn
    (.of_forall fun _↦by simpa [Finset.prod_fn] using DifferentiableOn.finsetProd (fun _ _↦by fun_prop)) isOpen_univ
theorem exp2_holo:Differentiable ℂ exp2:=by
  unfold exp2;fun_prop
theorem physical_holo {τ:ℂ}(T:0<τ.im):Differentiable ℂ (physical τ):=by
  have Q:‖exp2 τ‖<1:=by
    rw [exp2_norm,Real.exp_lt_one_iff];nlinarith [Real.pi_pos,mul_pos Real.pi_pos T]
  unfold physical theta
  exact ((poch_holo Q).comp exp2_holo).mul ((poch_holo Q).comp
    (Differentiable.div (by fun_prop) exp2_holo exp2_ne))
theorem theta1_holo {τ:ℂ}(T:0<τ.im):Differentiable ℂ (theta1Hat τ):=by
  unfold theta1Hat
  exact (exp2_holo.comp (by fun_prop)).mul (physical_holo T)
theorem pair_diff {τ:ℂ}(T:0<τ.im)(δ z:ℂ)(H:physical τ (δ-z)≠0):
    DifferentiableAt ℂ (pair τ δ) z:=by
  unfold pair
  exact ((exp2_holo.differentiableAt).comp z (by fun_prop)).mul
    (((physical_holo T).differentiableAt.comp z (by fun_prop)).div
      ((physical_holo T).differentiableAt.comp z (by fun_prop)) H)
theorem kernel_diff {τ:ℂ}(T:0<τ.im)(δ:Fin 3→ℂ)(z:ℂ)(H:∀a,physical τ (δ a-z)≠0):
    DifferentiableAt ℂ (kernel τ δ) z:=by
  unfold kernel
  simpa [Finset.prod_fn] using (DifferentiableAt.finsetProd (u:=Finset.univ) (fun i _↦pair_diff T _ _ (H i)))
#print axioms physical_holo
#print axioms kernel_diff
end AdS5CFT4.Localization.TwistedBethe
