import AdS5CFT4.Localization.RectangleMidpointBinding
import Mathlib.MeasureTheory.Integral.Prod
/-! The physical mixed rectangular kernel is uniformly measurable and L¹
in all colors, including actual collision configurations. No pointwise
absolute bounds on the separate complex residues are assumed. -/
noncomputable section
open Real Finset MeasureTheory Filter
namespace AdS5CFT4.Localization.RectangleMidpoint
open InstantonRectangle

theorem lor_integral {A:ℝ}(A0:0<A)(b:ℝ):
    (∫x:ℝ,lor A (x-b))=Real.pi/A:=by
  have E:(fun x:ℝ↦lor A x)=(fun x:ℝ↦(A^2)⁻¹*(1+(A⁻¹*x)^2)⁻¹):=by
    funext x
    unfold lor
    have J:0<x^2+A^2:=by positivity
    have L:0<1+(A⁻¹*x)^2:=by positivity
    field_simp [A0.ne',J.ne',L.ne'] <;>ring
  rw [integral_sub_right_eq_self (f:=fun x:ℝ↦lor A x) b,E,integral_const_mul,
    integral_univ_inv_one_add_mul_sq,abs_of_pos (inv_pos.mpr A0)]
  field_simp [A0.ne'] <;>ring

theorem joint_kernel_cont{N:ℕ}{A:ℝ}(A0:0<A)(B:ℝ):
    Continuous (fun z:(Fin N→ℝ)×ℝ↦productKernel A B z.1 z.2):=by
  unfold productKernel
  refine (continuous_finsetProd (univ:Finset (Fin N)) (fun i _↦?_)).sub continuous_const
  have H:Continuous (fun z:(Fin N→ℝ)×ℝ↦(z.2-z.1 i)^2+A^2):=by fun_prop
  exact continuous_const.sub (continuous_const.div H (by intro z;change (z.2-z.1 i)^2+A^2≠0;positivity))

theorem joint_jet_cont{N:ℕ}{A:ℝ}(A0:0<A)(B:ℝ):
    Continuous (fun z:(Fin N→ℝ)×ℝ↦productJet A B z.1 z.2):=by
  have L(i:Fin N):Continuous (fun z:(Fin N→ℝ)×ℝ↦lor A (z.2-z.1 i)):=by
    unfold lor
    have H:Continuous (fun z:(Fin N→ℝ)×ℝ↦(z.2-z.1 i)^2+A^2):=by fun_prop
    exact H.inv₀ (by intro z;positivity)
  unfold productJet weightD weight
  exact continuous_finsetSum univ (fun i _↦(continuous_const.mul ((L i).pow 2)).mul
    (continuous_finsetProd (univ.erase i) (fun j _↦continuous_const.sub (continuous_const.mul (L j)))))

theorem readout_measurable(N:ℕ){p q:ℝ}(P:0<p)(Q:0<q):
    StronglyMeasurable (smoothReadout (N:=N) p q):=by
  have K:= (joint_kernel_cont (N:=N) (width_pos P Q) (strength p q)).stronglyMeasurable.integral_prod_right' (ν:=volume)
  have J:= (joint_jet_cont (N:=N) (width_pos P Q) (strength p q)).stronglyMeasurable.integral_prod_right' (ν:=volume)
  unfold smoothReadout
  simpa only [Pi.add_apply,div_eq_mul_inv,mul_comm _ ((2*Real.pi)⁻¹)] using ((K.const_mul (coeff p q).re).add (J.const_mul (corr p q/(2*(strength p q:ℂ))).re)).const_mul ((2*Real.pi)⁻¹)

theorem kernel_uniform{N:ℕ}{A:ℝ}(A0:0<A)(B:ℝ)(a:Fin N→ℝ):
    |∫x:ℝ,productKernel A B a x|≤(factorBound A B)^N*|B| *(N*Real.pi/A):=by
  have H:Integrable (fun x:ℝ↦((factorBound A B)^N*|B|)*(∑i:Fin N,lor A (x-a i))):=
    (integrable_finsetSum univ (fun i _↦lor_integrable A0 (a i))).const_mul _
  have E:∀x:ℝ,|productKernel A B a x|≤((factorBound A B)^N*|B|)*(∑i:Fin N,lor A (x-a i)):=by
    intro x
    simpa [productKernel,weight,lor,div_eq_mul_inv] using complement_bound A0 B a x univ
  have J:=integral_mono_of_nonneg (f:=fun x:ℝ↦|productKernel A B a x|) (Eventually.of_forall fun _↦abs_nonneg _) H (Eventually.of_forall E)
  calc _≤∫x:ℝ,|productKernel A B a x|:=by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (productKernel A B a)
       _≤_:=J.trans_eq (by rw [integral_const_mul,integral_finsetSum _ (fun i _↦lor_integrable A0 (a i))];simp [lor_integral A0,mul_div_assoc])

theorem jet_uniform{N:ℕ}{A:ℝ}(A0:0<A)(B:ℝ)(a:Fin N→ℝ):
    |∫x:ℝ,productJet A B a x|≤(64*A*|B| *(localFactorBound A B)^N)*(N*Real.pi/A^3):=by
  have H:Integrable (fun x:ℝ↦(A^2)⁻¹*(∑i:Fin N,lor A (x-a i))):=
    (integrable_finsetSum univ (fun i _↦lor_integrable A0 (a i))).const_mul _
  have E:∀x:ℝ,(∑i:Fin N,(lor A (x-a i))^2)≤(A^2)⁻¹*(∑i:Fin N,lor A (x-a i)):=by
    intro x
    rw [mul_sum]
    apply sum_le_sum;intro i _
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (lor_range A0 _).2 (lor_range A0 _).1
  have R:∀x:ℝ, |productJet A B a x|≤(64*A*|B| *(localFactorBound A B)^N)*((A^2)⁻¹*(∑i:Fin N,lor A (x-a i))):=by
    intro x
    apply (major_bound A0 (by linarith) (by linarith) B a x).trans
    unfold major
    exact mul_le_mul_of_nonneg_left (E x) (by unfold localFactorBound;positivity)
  have J:=integral_mono_of_nonneg (f:=fun x:ℝ↦|productJet A B a x|) (Eventually.of_forall fun _↦abs_nonneg _) (H.const_mul _) (Eventually.of_forall R)
  calc _≤∫x:ℝ,|productJet A B a x|:=by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (productJet A B a)
       _≤_:=J.trans_eq (by rw [integral_const_mul,integral_const_mul,integral_finsetSum _ (fun i _↦lor_integrable A0 (a i))];simp only [lor_integral A0,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];field_simp [A0.ne'])
theorem readout_uniform {N:ℕ}{p q:ℝ}(P:0<p)(Q:0<q)(a:Fin N→ℝ):
    |smoothReadout p q a|≤
      (|(coeff p q).re| *((factorBound (width p q) (strength p q))^N*|strength p q| *(N*Real.pi/(width p q)))+
        |(corr p q/(2*(strength p q:ℂ))).re| *(64*(width p q)*|strength p q| *(localFactorBound (width p q) (strength p q))^N*(N*Real.pi/(width p q)^3)))/(2*Real.pi):=by
  unfold smoothReadout
  rw [abs_div,abs_of_pos (by positivity:0<2*Real.pi)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (kernel_uniform (width_pos P Q) (strength p q) a) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (jet_uniform (width_pos P Q) (strength p q) a) (abs_nonneg _))
theorem integrable_readout {N:ℕ}{p q:ℝ}(P:0<p)(Q:0<q)(μ:Measure (Fin N→ℝ))[IsFiniteMeasure μ]:
    Integrable (smoothReadout (N:=N) p q) μ:=by
  let K := (|(coeff p q).re| *((factorBound (width p q) (strength p q))^N*|strength p q| *(N*Real.pi/(width p q)))+
        |(corr p q/(2*(strength p q:ℂ))).re| *(64*(width p q)*|strength p q| *(localFactorBound (width p q) (strength p q))^N*(N*Real.pi/(width p q)^3)))/(2*Real.pi)
  apply (integrable_const (μ:=μ) K).mono' (readout_measurable N P Q).aestronglyMeasurable
  filter_upwards with a
  rw [Real.norm_eq_abs]
  exact readout_uniform P Q a
#print axioms readout_measurable
#print axioms integrable_readout
#print axioms kernel_uniform
#print axioms jet_uniform
end AdS5CFT4.Localization.RectangleMidpoint
