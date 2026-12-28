import AdS5CFT4.Localization.MassHessian
/-! # Actual mixed localization mass response for a positive observable
An arbitrary exponentially bounded finite-Cartan insertion can be
included in the real massive determinant before both differentiations.
The normalized logarithm's mass Hessian is the connected covariance
between that insertion and the true Barnes curvature pair sum.
This is the zero-instanton finite-dimensional result, not by itself
a defect-CFT insertion Ward theorem. -/
noncomputable section
open MeasureTheory Real Filter Finset Set
open scoped Topology
namespace AdS5CFT4.Localization.MassWilson
open MassAction MassLinear MassEnvelope MassHessian

structure Test (N:ℕ) where
  w : cartan N→ℝ
  measurable : Measurable w
  positive : ∀x,0<w x
  cap : ℝ
  slope : ℝ
  bound : ∀x,w x≤cap*exp (slope*size x)

local instance (N:ℕ):NeZero (weylMeasure N):=⟨by
  intro H
  have E:=MassLinear.measure_one N
  rw [H,integral_zero_measure] at E
  exact (partition_pos N).ne' E.symm⟩

def wdom{N:ℕ}(W:Test N)(s:ℝ)(x:cartan N):ℝ:=W.cap*exp (W.slope*size x)*dom s x
def weightedZ{N:ℕ}(W:Test N)(s m:ℝ):ℝ:=∫x,W.w x*F s m x ∂weylMeasure N
def weightedZ1{N:ℕ}(W:Test N)(s m:ℝ):ℝ:=∫x,W.w x*F1 s m x ∂weylMeasure N

theorem dom_integrable{N:ℕ}(W:Test N)(s:ℝ):Integrable (wdom W s) (weylMeasure N):=by
  refine ((size_exp N (W.slope+3*C N s)).const_mul (W.cap*2*exp (3*C N s))).congr ?_
  filter_upwards with x
  unfold wdom dom E
  rw [show 3*(C N s*(size x+1))=3*C N s+3*C N s*size x by ring,Real.exp_add,
    show (W.slope+3*C N s)*size x=W.slope*size x+3*C N s*size x by ring,Real.exp_add]
  ring

theorem weighted_envelope{N:ℕ}(W:Test N)(s:ℝ)(x:cartan N){m:ℝ}(H:m∈Icc (-1:ℝ) 1):
    ‖W.w x*F s m x‖≤wdom W s x ∧ ‖W.w x*F1 s m x‖≤wdom W s x ∧
      ‖W.w x*F2 s m x‖≤wdom W s x:=by
  rcases insertion_envelope s x H with ⟨A,B,C⟩
  have E:0≤W.cap*exp (W.slope*size x):=(W.positive x).le.trans (W.bound x)
  unfold wdom
  simp only [norm_mul,Real.norm_eq_abs (W.w x),abs_of_pos (W.positive x)]
  exact ⟨mul_le_mul (W.bound x) A (norm_nonneg _) E,
    mul_le_mul (W.bound x) B (norm_nonneg _) E,mul_le_mul (W.bound x) C (norm_nonneg _) E⟩

theorem d_weightedZ{N:ℕ}(W:Test N)(s:ℝ){m:ℝ}(H:m∈Ioo (-1:ℝ) 1):
    HasDerivAt (weightedZ W s) (weightedZ1 W s m) m:=by
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=fun t x↦W.w x*F s t x)
    (F':=fun t x↦W.w x*F1 s t x) (Icc_mem_nhds H.1 H.2)
    (Eventually.of_forall fun t↦(W.measurable.mul (insertion_meas N s t).1).aestronglyMeasurable)
    ((dom_integrable W s).mono' (W.measurable.mul (insertion_meas N s m).1).aestronglyMeasurable
      (Eventually.of_forall fun x↦(weighted_envelope W s x (Ioo_subset_Icc_self H)).1))
    (W.measurable.mul (insertion_meas N s m).2.1).aestronglyMeasurable
    (Eventually.of_forall fun x t T↦(weighted_envelope W s x T).2.1)
    (dom_integrable W s)
    (Eventually.of_forall fun x t _↦(d0 s x t).const_mul (W.w x))).2

theorem weightedZ1_d0{N:ℕ}(W:Test N)(s:ℝ):
    HasDerivAt (weightedZ1 W s) (∫x,W.w x*insert s x ∂weylMeasure N) 0:=by
  have H:(0:ℝ)∈Ioo (-1:ℝ) 1:=by norm_num
  have D := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=fun t x↦W.w x*F1 s t x)
    (F':=fun t x↦W.w x*F2 s t x) (Icc_mem_nhds H.1 H.2)
    (Eventually.of_forall fun t↦(W.measurable.mul (insertion_meas N s t).2.1).aestronglyMeasurable)
    ((dom_integrable W s).mono' (W.measurable.mul (insertion_meas N s 0).2.1).aestronglyMeasurable
      (Eventually.of_forall fun x↦(weighted_envelope W s x (Ioo_subset_Icc_self H)).2.1))
    (W.measurable.mul (insertion_meas N s 0).2.2).aestronglyMeasurable
    (Eventually.of_forall fun x t T↦(weighted_envelope W s x T).2.2)
    (dom_integrable W s) (Eventually.of_forall fun x t _↦(d1 s x t).const_mul (W.w x))).2
  change HasDerivAt (fun m:ℝ↦∫x,W.w x*F1 s m x ∂weylMeasure N) _ 0
  simpa only [F2,F,L_zero,L1_zero,L2_zero,exp_zero,zero_pow (by decide:2≠0),zero_add,one_mul] using D

theorem weightedZ_zero{N:ℕ}(W:Test N)(s:ℝ):
    weightedZ W s 0=∫x,W.w x ∂weylMeasure N:=by simp [weightedZ,F]
theorem weightedZ1_zero{N:ℕ}(W:Test N)(s:ℝ):weightedZ1 W s 0=0:=by simp [weightedZ1,F1]

theorem observable_int{N:ℕ}(W:Test N):Integrable W.w (weylMeasure N):=by
  apply (dom_integrable W 0).mono' W.measurable.aestronglyMeasurable
  filter_upwards with x
  simpa [F] using (weighted_envelope W 0 x (show (0:ℝ)∈Icc (-1:ℝ) 1 by norm_num)).1

theorem weightedZ_positive0{N:ℕ}(W:Test N)(s:ℝ):0<weightedZ W s 0:=by
  rw [weightedZ_zero,integral_pos_iff_support_of_nonneg (fun x↦(W.positive x).le) (observable_int W)]
  have E:Function.support W.w=univ:=by
    ext x
    simp [Function.mem_support,(W.positive x).ne']
  rw [E]
  exact pos_iff_ne_zero.mpr (Measure.measure_univ_ne_zero.mpr (NeZero.ne (weylMeasure N)))

theorem own_log_hessian{N:ℕ}(W:Test N)(s:ℝ):
    deriv (deriv (fun m↦log (weightedZ W s m))) 0=
      (∫x,W.w x*insert s x ∂weylMeasure N)/(∫x,W.w x ∂weylMeasure N):=by
  have H:(0:ℝ)∈Ioo (-1:ℝ) 1:=by norm_num
  have D:=d_weightedZ W s H
  have P:weightedZ W s 0≠0:=(weightedZ_positive0 W s).ne'
  have E:deriv (fun m↦log (weightedZ W s m))=ᶠ[𝓝 0] (fun m↦weightedZ1 W s m/weightedZ W s m):=by
    filter_upwards [Ioo_mem_nhds H.1 H.2,D.continuousAt.eventually_ne P] with m M A
    exact ((d_weightedZ W s M).log A).deriv
  rw [E.deriv_eq,((weightedZ1_d0 W s).fun_div D P).deriv,weightedZ1_zero,weightedZ_zero]
  rw [weightedZ_zero] at P
  field_simp [P]
  ring

def normalized{N:ℕ}(W:Test N)(s m:ℝ):ℝ:=weightedZ W s m/Z N s m

theorem mixed_log_hessian{N:ℕ}(W:Test N)(s:ℝ):
    deriv (deriv (fun m↦log (normalized W s m))) 0=
      (∫x,W.w x*insert s x ∂weylMeasure N)/(∫x,W.w x ∂weylMeasure N)-
      response N s:=by
  have H:(0:ℝ)∈Ioo (-1:ℝ) 1:=by norm_num
  have D:=d_weightedZ W s H
  have E:=dZ N s H
  have P:weightedZ W s 0≠0:=(weightedZ_positive0 W s).ne'
  have Q:Z N s 0≠0:=by rw [Z_zero];exact (partition_pos N).ne'
  have J:deriv (fun m↦log (normalized W s m))=ᶠ[𝓝 0]
      (fun m↦deriv (fun t↦log (weightedZ W s t)) m-deriv (fun t↦log (Z N s t)) m):=by
    filter_upwards [Ioo_mem_nhds H.1 H.2,D.continuousAt.eventually_ne P,E.continuousAt.eventually_ne Q] with m M A B
    have V:(fun t↦log (normalized W s t))=ᶠ[𝓝 m]
        (fun t↦log (weightedZ W s t)-log (Z N s t)):=by
      filter_upwards [(d_weightedZ W s M).continuousAt.eventually_ne A,(dZ N s M).continuousAt.eventually_ne B] with t T U
      exact log_div T U
    rw [V.deriv_eq]
    exact deriv_sub (((d_weightedZ W s M).log A).differentiableAt) (((dZ N s M).log B).differentiableAt)
  rw [J.deriv_eq]
  have A: DifferentiableAt ℝ (deriv (fun t↦log (weightedZ W s t))) 0:=by
    have V:deriv (fun m↦log (weightedZ W s m))=ᶠ[𝓝 0] (fun m↦weightedZ1 W s m/weightedZ W s m):=by
      filter_upwards [Ioo_mem_nhds H.1 H.2,D.continuousAt.eventually_ne P] with m M R
      exact ((d_weightedZ W s M).log R).deriv
    exact (((weightedZ1_d0 W s).fun_div D P).differentiableAt).congr_of_eventuallyEq V
  have B: DifferentiableAt ℝ (deriv (fun t↦log (Z N s t))) 0:=by
    have V:deriv (fun m↦log (Z N s m))=ᶠ[𝓝 0] (fun m↦Z1 N s m/Z N s m):=by
      filter_upwards [Ioo_mem_nhds H.1 H.2,E.continuousAt.eventually_ne Q] with m M R
      exact ((dZ N s M).log R).deriv
    exact (((integral_d1 N s).fun_div E Q).differentiableAt).congr_of_eventuallyEq V
  rw [deriv_fun_sub A B,own_log_hessian,log_mass_hessian]

#print axioms mixed_log_hessian
end AdS5CFT4.Localization.MassWilson
