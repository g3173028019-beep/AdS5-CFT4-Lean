import AdS5CFT4.Localization.MassWilsonHessian
/-! # Signed local chiral Cartan insertions in the actual massive measure
Unlike a Wilson exponential, a normal-ordered chiral polynomial is
not positive. Use a real positive majorant only for domination; keep
the sign and the exact untruncated insertion in both mass derivatives.
No existence is assumed for an arbitrary real superpotential exponential.
-/
noncomputable section
open Real MeasureTheory Finset Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.MassLocal
open MassLinear MassEnvelope MassHessian MassAction MassWilson

structure Signed (N:ℕ) where
  f : cartan N→ℝ
  meas : Measurable f
  cap : ℝ
  slope : ℝ
  cap0 : 0≤cap
  slope0 : 0≤slope
  bound : ∀x,|f x|≤cap*exp (slope*size x)

def major{N:ℕ}(A:Signed N):Test N where
  w:=fun x↦|A.f x|+1
  measurable:=(continuous_abs.measurable.comp A.meas).add_const 1
  positive:=fun x↦by positivity
  cap:=A.cap+1
  slope:=A.slope
  bound:=fun x↦by
    have H:1≤exp (A.slope*size x):=by simpa using exp_le_exp.mpr (mul_nonneg A.slope0 (size_nonneg x))
    linarith only [A.bound x,H,show (A.cap+1)*exp (A.slope*size x)=
      A.cap*exp (A.slope*size x)+exp (A.slope*size x) by ring]

theorem signed_envelope{N:ℕ}(A:Signed N)(s:ℝ)(x:cartan N){m:ℝ}(H:m∈Icc (-1:ℝ) 1):
    ‖A.f x*F s m x‖≤wdom (major A) s x ∧
    ‖A.f x*F1 s m x‖≤wdom (major A) s x ∧
    ‖A.f x*F2 s m x‖≤wdom (major A) s x:=by
  rcases weighted_envelope (major A) s x H with ⟨B,C,D⟩
  have V:‖A.f x‖≤‖(major A).w x‖:=by
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ((major A).positive x)]
    unfold major
    linarith
  simp only [norm_mul] at B C D ⊢
  exact ⟨(mul_le_mul_of_nonneg_right V (norm_nonneg _)).trans B,
    (mul_le_mul_of_nonneg_right V (norm_nonneg _)).trans C,
    (mul_le_mul_of_nonneg_right V (norm_nonneg _)).trans D⟩

def V{N:ℕ}(A:Signed N)(s m:ℝ):ℝ:=∫x,A.f x*F s m x ∂weylMeasure N
def V1{N:ℕ}(A:Signed N)(s m:ℝ):ℝ:=∫x,A.f x*F1 s m x ∂weylMeasure N

theorem V_derivative{N:ℕ}(A:Signed N)(s:ℝ){m:ℝ}(H:m∈Ioo (-1:ℝ) 1):
    HasDerivAt (V A s) (V1 A s m) m:=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=fun t x↦A.f x*F s t x)
    (F':=fun t x↦A.f x*F1 s t x) (Icc_mem_nhds H.1 H.2)
    (Eventually.of_forall (fun t↦(A.meas.mul (insertion_meas N s t).1).aestronglyMeasurable))
    ((dom_integrable (major A) s).mono' (A.meas.mul (insertion_meas N s m).1).aestronglyMeasurable
      (Eventually.of_forall fun x↦(signed_envelope A s x (Ioo_subset_Icc_self H)).1))
    (A.meas.mul (insertion_meas N s m).2.1).aestronglyMeasurable
    (Eventually.of_forall fun x t T↦(signed_envelope A s x T).2.1)
    (dom_integrable (major A) s)
    (Eventually.of_forall fun x t _↦(d0 s x t).const_mul (A.f x))).2

theorem V1_derivative_zero{N:ℕ}(A:Signed N)(s:ℝ):
    HasDerivAt (V1 A s) (∫x,A.f x*MassAction.insert s x ∂weylMeasure N) 0:=by
  have H:(0:ℝ)∈Ioo (-1:ℝ) 1:=by norm_num
  have D:=(hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=fun t x↦A.f x*F1 s t x)
    (F':=fun t x↦A.f x*F2 s t x) (Icc_mem_nhds H.1 H.2)
    (Eventually.of_forall fun t↦(A.meas.mul (insertion_meas N s t).2.1).aestronglyMeasurable)
    ((dom_integrable (major A) s).mono' (A.meas.mul (insertion_meas N s 0).2.1).aestronglyMeasurable
      (Eventually.of_forall fun x↦(signed_envelope A s x (Ioo_subset_Icc_self H)).2.1))
    (A.meas.mul (insertion_meas N s 0).2.2).aestronglyMeasurable
    (Eventually.of_forall fun x t T↦(signed_envelope A s x T).2.2)
    (dom_integrable (major A) s)
    (Eventually.of_forall fun x t _↦(d1 s x t).const_mul (A.f x))).2
  change HasDerivAt (fun m:ℝ↦∫x,A.f x*F1 s m x ∂weylMeasure N) _ 0
  simpa only [F2,F,L_zero,L1_zero,L2_zero,exp_zero,zero_pow (by decide:2≠0),zero_add,one_mul] using D

theorem signed_int{N:ℕ}(A:Signed N):
    Integrable A.f (weylMeasure N):=by
  apply (observable_int (major A)).mono' A.meas.aestronglyMeasurable
  exact Eventually.of_forall (fun x↦by rw [Real.norm_eq_abs];change |A.f x|≤|A.f x|+1;linarith)

theorem signed_insert_int{N:ℕ}(A:Signed N)(s:ℝ):
    Integrable (fun x↦A.f x*MassAction.insert s x) (weylMeasure N):=by
  apply (dom_integrable (major A) s).mono' (A.meas.mul
    (show Measurable (MassAction.insert s (N:=N)) by unfold MassAction.insert gap;fun_prop)).aestronglyMeasurable
  filter_upwards with x
  simpa [F2,F] using (signed_envelope A s x (show (0:ℝ)∈Icc (-1:ℝ) 1 by norm_num)).2.2

@[simp] theorem V_zero{N:ℕ}(A:Signed N)(s:ℝ):
    V A s 0=∫x,A.f x ∂weylMeasure N:=by simp [V,F]
@[simp] theorem V1_zero{N:ℕ}(A:Signed N)(s:ℝ):V1 A s 0=0:=by simp [V1,F1]

#print axioms V_derivative
#print axioms V1_derivative_zero
end AdS5CFT4.Localization.MassLocal
