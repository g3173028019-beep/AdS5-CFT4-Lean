import AdS5CFT4.Localization.MassWilsonHermiteObserved
/-! At rank two every marked pair exhausts the physical colors,
so the genuine three-mark term is absent, not an extrapolated
negative-rank formula. The vacuum circle normalization agrees
with the previously proved exact Wilson loop at every finite rank. -/
noncomputable section
open MeasureTheory Finset Real
namespace AdS5CFT4.Localization.MassWilson
open JointHermite MassHessian

theorem circleMean_wilson(N:ℕ)(N0:0<N)(t:ℝ):circleMean N t=wilson N t:=by
  unfold circleMean traceCircle oneBody wilson
  simp only [Bool.false_eq_true,ite_false]
  rw [integral_div,integral_finsetSum _ (fun i _↦(show Integrable (fun a:cartan N↦exp (t*a i)) (weylMeasure N) from mark_int N0 false t i))]
  simp only [oneBody,Bool.false_eq_true,ite_false,integral_weylMeasure,←sourceWeight_single]
  change ((∑i:Fin N,sourceIntegral (singleSource i t))/N)/partition N=_
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem true_diag_mean(N:ℕ)(N0:0<N)(t:ℝ):
    (∫z:ℝ,exp (t*z)*HermiteKernel.kernel N z z ∂stdGaussian)=(N:ℝ)*circleMean N t:=by
  have E(z:ℝ):HermiteKernel.kernel N z z=∑i:Fin N,orbitalPair i i z:=by
    rw [HermiteKernel.kernel_fin]
    rfl
  simp_rw [E,mul_sum]
  have I(i:Fin N):Integrable (fun z:ℝ↦exp (t*z)*orbitalPair i i z) stdGaussian:=by
    apply (tilted_orb_zero_int i i t).congr
    filter_upwards with z
    unfold tiltedOrb
    ring
  rw [integral_finsetSum _ (fun i _↦I i),circleMean_wilson N N0 t,wilson_orbital_trace]
  have H(i:Fin N):(∫z:ℝ,exp (t*z)*orbitalPair i i z ∂stdGaussian)=AdS5CFT4.Localization.orbital i t:=by
    unfold AdS5CFT4.Localization.orbital hermiteGram orbitalPair gaussianPoly
    rw [←integral_div]
    apply integral_congr_ae
    filter_upwards with z
    unfold WilsonMultiplicative.hfun
    simp [Polynomial.eval_mul]
    ring
  simp_rw [H]
  field_simp [show (N:ℝ)≠0 by exact_mod_cast N0.ne']

theorem rank2_trace_pair(s t:ℝ)(x:cartan 2):
    traceCircle false t x*MassAction.insert s x=
      (∑j:Fin 2,∑k:Fin 1,pairMixed s t (x j,x (j.succAbove k)))/2:=by
  rw [insert_pair 0]
  unfold traceCircle oneBody
  simp only [Bool.false_eq_true,ite_false,Nat.cast_ofNat]
  rw [div_mul_eq_mul_div,mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  have E:(∑i:Fin 2,exp (t*x i))=exp (t*x j)+exp (t*x (j.succAbove k)):=by
    rw [Fin.sum_univ_succAbove _ j,Fin.sum_univ_one]
    have H:k=0:=by apply Fin.ext;omega
    rw [H]
  rw [E]
  unfold pairMixed
  ring

theorem rank2_mixed_pair_mean(s t:ℝ):
    (∫x:cartan 2,traceCircle false t x*MassAction.insert s x ∂weylMeasure 2)/partition 2=
       (∫p:ℝ×ℝ,pairMixed s t p*pairKernel 2 p.1 p.2 ∂stdGaussian.prod stdGaussian)/2:=by
  simp_rw [rank2_trace_pair]
  rw [integral_div]
  have H:((∫x:cartan 2,∑j:Fin 2,∑k:Fin 1,pairMixed s t (x j,x (j.succAbove k)) ∂weylMeasure 2)/2)/partition 2=
    JointHermite.observed 0 (pairMixed s t)/2:=by unfold JointHermite.observed;ring
  rw [H,actual_joint_observed 0 _ (pair_mixed_admissible _ s t)]

theorem actual_rank2_projection(s t:ℝ):
    circleMixed (N:=2) (by decide) true s t=
      (∫p:ℝ×ℝ,pairMixed s t p*pairKernel 2 p.1 p.2 ∂stdGaussian.prod stdGaussian)/(2*circleMean 2 t)-
        (∫p:ℝ×ℝ,pairReadout s p*pairKernel 2 p.1 p.2 ∂stdGaussian.prod stdGaussian):=by
  rw [circle_center_independent,actual_circle_mixed,pair_insert_mean 0,
    ←div_div_div_cancel_right₀ (partition_pos 2).ne']
  change ((∫x:cartan 2,traceCircle false t x*MassAction.insert s x ∂weylMeasure 2)/partition 2)/
    circleMean 2 t - _ = _
  rw [rank2_mixed_pair_mean]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

#print axioms actual_rank2_projection
#print axioms true_diag_mean
end AdS5CFT4.Localization.MassWilson
