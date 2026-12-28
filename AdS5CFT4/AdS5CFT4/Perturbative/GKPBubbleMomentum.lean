import AdS5CFT4.Perturbative.CuspSunsetMomentum

/-! Actual two-dimensional massive bubble master for the
long GKP string self-energy. First derive the compact
Feynman parameter from a true FTC, complete the original
momentum square, integrate the measured two-plane and
justify the positive-order exchange. This is the Euclidean
region; continuation to negative external norm-squared is
a separate parameter-domain construction. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKPBubble
open Real Set MeasureTheory
open AdS5CFT4.Perturbative.CuspSunset
open AdS5CFT4.Protected.Witten.Contact (positive_fubini)
open scoped Interval

def affine(A B x:ℝ):ℝ:=(1-x)*A+x*B

theorem affine_pos {A B x:ℝ}(P:0< A)(Q:0< B)(X:x∈Icc (0:ℝ) 1):0< affine A B x:=by
  rcases eq_or_lt_of_le X.2 with h|h
  · subst x;simpa [affine] using Q
  · unfold affine
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) P) (mul_nonneg X.1 Q.le)

theorem compact_pair {A B:ℝ}(P:0< A)(Q:0< B):
    (∫x in Ioo (0:ℝ) 1,1/(affine A B x)^2)=1/(A*B):=by
  let F:ℝ→ℝ:=fun x=>x/(A*affine A B x)
  have D(x:ℝ)(X:x∈uIcc (0:ℝ) 1):HasDerivAt F (1/(affine A B x)^2) x:=by
    have R:0< affine A B x:=affine_pos P Q (by simpa [uIcc_of_le zero_le_one] using X)
    have H:HasDerivAt (affine A B) (B-A) x:=by
      convert ((((hasDerivAt_id x).const_sub 1).mul_const A).add ((hasDerivAt_id x).mul_const B)) using 1
      · funext y;unfold affine;simp only [id,Pi.add_apply] <;> ring
      · ring
    convert (hasDerivAt_id x).div (H.const_mul A) (mul_ne_zero P.ne' R.ne') using 1
    · rfl
    · field_simp [P.ne',R.ne']
      unfold affine
      simp only [id]
      ring
  have C:ContinuousOn (fun x=>1/(affine A B x)^2) (uIcc (0:ℝ) 1):=by
    intro x X
    have R:0< affine A B x:=affine_pos P Q (by simpa [uIcc_of_le zero_le_one] using X)
    apply ContinuousAt.continuousWithinAt
    unfold affine at *
    fun_prop (disch:=positivity)
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt D C.intervalIntegrable]
  simp [F,affine]

def massDen(A B z x:ℝ):ℝ:=affine A B x+x*(1-x)*z

theorem massDen_pos {A B z x:ℝ}(P:0< A)(Q:0< B)(Z:0≤ z)(X:x∈Icc (0:ℝ) 1):
    0< massDen A B z x:=by
  unfold massDen
  exact add_pos_of_pos_of_nonneg (affine_pos P Q X)
    (mul_nonneg (mul_nonneg X.1 (sub_nonneg.mpr X.2)) Z)

def vertex(A B:ℝ)(p q:ℂ)(x:ℝ):ℝ:=
  1/(affine (A+‖q‖^2) (B+‖q+p‖^2) x)^2

theorem vertex_square(A B x:ℝ)(p q:ℂ):
    affine (A+‖q‖^2) (B+‖q+p‖^2) x=‖q+(x:ℂ)*p‖^2+massDen A B (‖p‖^2) x:=by
  unfold massDen affine
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem vertex_q {A B:ℝ}(P:0< A)(Q:0< B)(p:ℂ){x:ℝ}(X:x∈Ioo (0:ℝ) 1):
    (∫q:ℂ,vertex A B p q x)=π/massDen A B (‖p‖^2) x:=by
  let D:=massDen A B (‖p‖^2) x
  have M:0< D:=massDen_pos P Q (by positivity) (Ioo_subset_Icc_self X)
  simp_rw [vertex,vertex_square]
  rw [integral_add_right_eq_self (fun q:ℂ=>1/(‖q‖^2+D)^2) ((x:ℂ)*p),exact_planar_square M]

theorem compact_integrable {A B z:ℝ}(P:0< A)(Q:0< B)(Z:0≤ z):
    IntegrableOn (fun x=>π/massDen A B z x) (Ioo (0:ℝ) 1):=by
  refine IntegrableOn.mono_set ?_ Ioo_subset_Icc_self
  apply ContinuousOn.integrableOn_Icc
  intro x X
  have D:=massDen_pos P Q Z X
  exact ContinuousAt.continuousWithinAt (by unfold massDen affine at *;fun_prop (disch:=exact D.ne'))

def momentumBubble(A B:ℝ)(p:ℂ):ℝ:=
  (1/(2*π)^2)*(∫q:ℂ,1/((A+‖q‖^2)*(B+‖q+p‖^2)))

def parameterBubble(A B z:ℝ):ℝ:=
  1/(4*π)*(∫x in Ioo (0:ℝ) 1,1/massDen A B z x)

theorem positive_product {A B:ℝ}(P:0< A)(Q:0< B)(p:ℂ):
    Integrable (Function.uncurry (fun x:ℝ=>fun q:ℂ=>vertex A B p q x))
      ((volume.restrict (Ioo (0:ℝ) 1)).prod volume):=by
  apply positive_fubini (fun x:ℝ=>fun q:ℂ=>vertex A B p q x)
  · unfold Function.uncurry vertex affine;fun_prop
  · exact ae_of_all _ (fun x=>ae_of_all _ (fun q=>by unfold vertex;positivity))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x X
    rw [vertex_q P Q p X]
    exact div_pos pi_pos (massDen_pos P Q (by positivity) (Ioo_subset_Icc_self X))
  · change 0 < ∫x in Ioo (0:ℝ) 1,∫q:ℂ,vertex A B p q x
    rw [setIntegral_congr_fun measurableSet_Ioo (fun x X=>vertex_q P Q p X)]
    have H:∀ᵐ x ∂(volume:Measure ℝ).restrict (Ioo 0 1),0 ≤ π/massDen A B (‖p‖^2) x:=by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x X
      exact (div_pos pi_pos (massDen_pos P Q (by positivity) (Ioo_subset_Icc_self X))).le
    apply (setIntegral_pos_iff_support_of_nonneg_ae H (compact_integrable P Q (by positivity))).mpr
    have E:Ioo (0:ℝ) 1 ⊆ Function.support (fun x=>π/massDen A B (‖p‖^2) x):=by
      intro x X
      exact (div_pos pi_pos (massDen_pos P Q (by positivity) (Ioo_subset_Icc_self X))).ne'
    rw [inter_eq_right.mpr E,Real.volume_Ioo]
    norm_num

theorem actual_momentum_bubble {A B:ℝ}(P:0< A)(Q:0< B)(p:ℂ):
    momentumBubble A B p=parameterBubble A B (‖p‖^2):=by
  have H:=integral_integral_swap (positive_product P Q p)
  change (∫x in Ioo (0:ℝ) 1,∫q:ℂ,vertex A B p q x)=
    (∫q:ℂ,∫x in Ioo (0:ℝ) 1,vertex A B p q x) at H
  rw [setIntegral_congr_fun measurableSet_Ioo (fun x X=>vertex_q P Q p X)] at H
  have K(q:ℂ):(∫x in Ioo (0:ℝ) 1,vertex A B p q x)=1/((A+‖q‖^2)*(B+‖q+p‖^2)):=
    compact_pair (by positivity) (by positivity)
  simp_rw [K] at H
  unfold momentumBubble parameterBubble
  rw [←H]
  simp_rw [div_eq_mul_inv]
  rw [integral_const_mul]
  field_simp [pi_ne_zero]
  <;> ring

#print axioms compact_pair
#print axioms actual_momentum_bubble
end AdS5CFT4.Perturbative.GKPBubble
