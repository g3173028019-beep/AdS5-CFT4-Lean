import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
/-! # Actual real-line Cauchy moments and the cancelling odd pair
The rational four-leg integrand uses translated Lorentzian first
and second powers, translated odd squared kernels, and one paired
odd first-power difference. Each individual odd first-power tail
is NOT L¹; we integrate the actual paired difference and prove
its integrability and zero integral by its logarithmic primitive.
-/
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DefectQuarticCauchy

def den(z x:ℝ):ℝ:=z^2+x^2
def k1(z x:ℝ):ℝ:=1/den z x
def k2(z x:ℝ):ℝ:=1/(den z x)^2
def o2(z x:ℝ):ℝ:=x/(den z x)^2
def oddPair(z x:ℝ):ℝ:=(x+1)/den z (x+1)-(x-1)/den z (x-1)
def F(z x:ℝ):ℝ:=x/den z x

theorem pos {z:ℝ}(Z:0<z)(x:ℝ):0<den z x:=by unfold den;positivity
theorem k_bound {z:ℝ}(Z:0<z)(x:ℝ):0≤k1 z x ∧k1 z x≤1/z^2:=by
  unfold k1
  refine ⟨by positivity [pos Z x],?_⟩
  exact one_div_le_one_div_of_le (sq_pos_of_pos Z) (by unfold den;exact le_add_of_nonneg_right (sq_nonneg x))

theorem scaling {z:ℝ}(Z:0<z)(x:ℝ):
    k1 z x=(1/z^2)*(1+(z⁻¹*x)^2)⁻¹:=by
  unfold k1 den
  have P:0<1+(z⁻¹*x)^2:=by positivity
  field_simp [Z.ne',P.ne',show z^2+x^2≠0 by positivity] <;>ring

theorem k1_integrable {z:ℝ}(Z:0<z):Integrable (k1 z):=by
  apply ((integrable_inv_one_add_mul_sq (inv_ne_zero Z.ne')).const_mul (1/z^2)).congr
  exact Eventually.of_forall (fun x ↦(scaling Z x).symm)

theorem k1_integral {z:ℝ}(Z:0<z):(∫x:ℝ,k1 z x)=π/z:=by
  simp_rw [scaling Z]
  rw [integral_const_mul,integral_univ_inv_one_add_mul_sq,abs_of_pos (inv_pos.2 Z)]
  field_simp [Z.ne'] <;>ring

theorem k2_integrable {z:ℝ}(Z:0<z):Integrable (k2 z):=by
  apply ((k1_integrable Z).const_mul (1/z^2)).mono'
  · apply Measurable.aestronglyMeasurable;unfold k2 den;fun_prop
  · filter_upwards with x
    have K:=k_bound Z x
    have E:k2 z x=(k1 z x)^2:=by unfold k1 k2;ring
    rw [Real.norm_eq_abs,E,abs_of_nonneg (sq_nonneg _),pow_two]
    exact mul_le_mul_of_nonneg_right K.2 K.1

theorem F_jet {z:ℝ}(Z:0<z)(x:ℝ):
    HasDerivAt (F z) (2*z^2*k2 z x-k1 z x) x:=by
  have D:HasDerivAt (den z) (2*x) x:=by unfold den;simpa [add_comm] using (((hasDerivAt_id x).pow 2).const_add (z^2))
  unfold F
  apply ((hasDerivAt_id x).fun_div D (pos Z x).ne').congr_deriv
  simp only [id_eq]
  unfold k2 k1
  field_simp [(pos Z x).ne'];unfold den;ring

theorem F_limit_at {z:ℝ}(Z:0<z)(l:Filter ℝ)
    (X:Tendsto (fun x:ℝ ↦x⁻¹) l (𝓝 0))(N:∀ᶠ x in l,x≠0):
    Tendsto (F z) l (𝓝 0):=by
  have D:Tendsto (fun x:ℝ ↦1+z^2*(x⁻¹)^2) l (𝓝 1):=by
    simpa using ((X.pow 2).const_mul (z^2)).const_add 1
  apply (show Tendsto (fun x:ℝ ↦x⁻¹/(1+z^2*(x⁻¹)^2)) l (𝓝 0) by convert X.div D one_ne_zero using 1 <;>norm_num).congr'
  filter_upwards [N] with x H
  unfold F den
  have P:=pos Z x
  field_simp [H,P.ne',show 1+z^2*x⁻¹^2≠0 by positivity] <;>ring

theorem k2_integral {z:ℝ}(Z:0<z):(∫x:ℝ,k2 z x)=π/(2*z^3):=by
  have I:Integrable (fun x:ℝ ↦2*z^2*k2 z x-k1 z x):=((k2_integrable Z).const_mul (2*z^2)).sub (k1_integrable Z)
  have B:=F_limit_at Z atBot tendsto_inv_atBot_zero ((eventually_lt_atBot (0:ℝ)).mono (fun _ H ↦H.ne))
  have T:=F_limit_at Z atTop tendsto_inv_atTop_zero ((eventually_gt_atTop (0:ℝ)).mono (fun _ H ↦H.ne'))
  have H:=integral_of_hasDerivAt_of_tendsto (F_jet Z) I B T
  rw [integral_sub ((k2_integrable Z).const_mul _) (k1_integrable Z),integral_const_mul,k1_integral Z,sub_self] at H
  apply mul_left_cancel₀ (show (2*z^2:ℝ)≠0 by positivity)
  calc (2*z^2)*(∫x:ℝ,k2 z x)=π/z:=by linarith [H]
    _=(2*z^2)*(π/(2*z^3)):=by field_simp [Z.ne'] <;>ring

theorem o2_integrable {z:ℝ}(Z:0<z):Integrable (o2 z):=by
  apply ((k1_integrable Z).const_mul (1/z)).mono'
  · apply Measurable.aestronglyMeasurable;unfold o2 den;fun_prop
  · filter_upwards with x
    have P:=pos Z x
    have H:z*|x|≤den z x:=by
      unfold den
      nlinarith only [sq_nonneg (z-|x|),sq_abs x, mul_nonneg Z.le (abs_nonneg x)]
    unfold o2 k1
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (sq_pos_of_pos P)]
    apply (div_le_iff₀ (sq_pos_of_pos P)).2
    have E:0<z*den z x:=mul_pos Z P
    field_simp [Z.ne',P.ne'] <;>nlinarith only [H]

theorem inverse_limit_at {z:ℝ}(Z:0<z)(l:Filter ℝ)
    (X:Tendsto (fun x:ℝ ↦x⁻¹) l (𝓝 0))(N:∀ᶠ x in l,x≠0):
    Tendsto (k1 z) l (𝓝 0):=by
  have D:Tendsto (fun x:ℝ ↦1+z^2*(x⁻¹)^2) l (𝓝 1):=by simpa using ((X.pow 2).const_mul (z^2)).const_add 1
  apply (show Tendsto (fun x:ℝ ↦(x⁻¹)^2/(1+z^2*(x⁻¹)^2)) l (𝓝 0) by convert (X.pow 2).div D one_ne_zero using 1 <;>norm_num).congr'
  filter_upwards [N] with x H
  unfold k1 den
  have P:=pos Z x
  field_simp [H,P.ne',show 1+z^2*x⁻¹^2≠0 by positivity] <;>ring

theorem o2_integral {z:ℝ}(Z:0<z):(∫x:ℝ,o2 z x)=0:=by
  let F(x:ℝ):ℝ:= -k1 z x/2
  have D(x:ℝ):HasDerivAt F (o2 z x) x:=by
    have H:HasDerivAt (den z) (2*x) x:=by unfold den;simpa using ((hasDerivAt_id x).pow 2).const_add (z^2)
    unfold F k1 o2
    have E:=(((hasDerivAt_const x (1:ℝ)).fun_div H (pos Z x).ne').neg).div_const 2
    apply E.congr_deriv
    field_simp [(pos Z x).ne'] <;>ring
  have B:=inverse_limit_at Z atBot tendsto_inv_atBot_zero ((eventually_lt_atBot (0:ℝ)).mono (fun _ H ↦H.ne))
  have T:=inverse_limit_at Z atTop tendsto_inv_atTop_zero ((eventually_gt_atTop (0:ℝ)).mono (fun _ H ↦H.ne'))
  have H:=integral_of_hasDerivAt_of_tendsto D (o2_integrable Z) (show Tendsto F atBot (𝓝 0) by simpa [F] using B.neg.div_const 2)
    (show Tendsto F atTop (𝓝 0) by simpa [F] using T.neg.div_const 2)
  simpa using H

theorem pair_decompose {z:ℝ}(Z:0<z)(x:ℝ):
    oddPair z x=2*(z^2+1-x^2)/(den z (x+1)*den z (x-1)):=by
  unfold oddPair
  field_simp [(pos Z (x+1)).ne',(pos Z (x-1)).ne']
  unfold den;ring

theorem pair_integrable {z:ℝ}(Z:0<z):Integrable (oddPair z):=by
  have I:Integrable (fun x:ℝ ↦k1 z (x+1)):=(k1_integrable Z).comp_add_right _
  have J:Integrable (fun x:ℝ ↦k1 z (x-1)):=(k1_integrable Z).comp_sub_right _
  apply (I.add J).mono'
  · unfold oddPair den;fun_prop
  · filter_upwards with x
    have P:=pos Z (x+1)
    have Q:=pos Z (x-1)
    have E:|2*(z^2+1-x^2)|≤den z (x+1)+den z (x-1):=by
      apply abs_le.mpr;unfold den;constructor <;>nlinarith [sq_nonneg z,sq_nonneg x]
    rw [Real.norm_eq_abs,pair_decompose Z,abs_div,abs_of_pos (mul_pos P Q)]
    change _≤k1 z (x+1)+k1 z (x-1)
    apply (div_le_iff₀ (mul_pos P Q)).2
    unfold k1
    convert E using 1
    field_simp [P.ne',Q.ne'] <;>ring

def pairPrim(z x:ℝ):ℝ:=log (den z (x+1)/den z (x-1))/2
theorem pair_jet {z:ℝ}(Z:0<z)(x:ℝ):
    HasDerivAt (pairPrim z) (oddPair z x) x:=by
  have A:HasDerivAt (fun t ↦den z (t+1)) (2*(x+1)) x:=by unfold den;simpa using (((hasDerivAt_id x).add_const 1).pow 2).const_add (z^2)
  have B:HasDerivAt (fun t ↦den z (t-1)) (2*(x-1)) x:=by unfold den;simpa using (((hasDerivAt_id x).sub_const 1).pow 2).const_add (z^2)
  have H:=(((A.log (pos Z (x+1)).ne').sub (B.log (pos Z (x-1)).ne')).div_const 2)
  have E:(fun t:ℝ ↦(log (den z (t+1))-log (den z (t-1)))/2)=pairPrim z:=by
    funext t;unfold pairPrim;rw [log_div (pos Z (t+1)).ne' (pos Z (t-1)).ne']
  rw [←E]
  apply H.congr_deriv
  unfold oddPair
  ring

theorem pair_limit_at {z:ℝ}(Z:0<z)(l:Filter ℝ)
    (X:Tendsto (fun x:ℝ ↦x⁻¹) l (𝓝 0))(N:∀ᶠ x in l,x≠0):
    Tendsto (pairPrim z) l (𝓝 0):=by
  have A:Tendsto (fun x:ℝ ↦z^2*(x⁻¹)^2+(1+x⁻¹)^2) l (𝓝 1):=by simpa using ((X.pow 2).const_mul (z^2)).add ((X.const_add 1).pow 2)
  have B:Tendsto (fun x:ℝ ↦z^2*(x⁻¹)^2+(1-x⁻¹)^2) l (𝓝 1):=by simpa using ((X.pow 2).const_mul (z^2)).add ((X.const_sub 1).pow 2)
  have C:Tendsto (fun x:ℝ ↦den z (x+1)/den z (x-1)) l (𝓝 1):=by
    apply (show Tendsto (fun x:ℝ ↦(z^2*(x⁻¹)^2+(1+x⁻¹)^2)/(z^2*(x⁻¹)^2+(1-x⁻¹)^2)) l (𝓝 1) by convert A.div B one_ne_zero using 1 <;>norm_num).congr'
    filter_upwards [N] with x H
    have P:=pos Z (x-1)
    unfold den at *
    field_simp [H,P.ne'] <;>ring
  have H:ContinuousAt log 1:=continuousAt_log one_ne_zero
  unfold pairPrim
  simpa [Function.comp_apply] using (H.tendsto.comp C).div_const 2

theorem pair_integral {z:ℝ}(Z:0<z):(∫x:ℝ,oddPair z x)=0:=by
  have B:=pair_limit_at Z atBot tendsto_inv_atBot_zero ((eventually_lt_atBot (0:ℝ)).mono (fun _ H ↦H.ne))
  have T:=pair_limit_at Z atTop tendsto_inv_atTop_zero ((eventually_gt_atTop (0:ℝ)).mono (fun _ H ↦H.ne'))
  simpa using integral_of_hasDerivAt_of_tendsto (pair_jet Z) (pair_integrable Z) B T

#print axioms k1_integral
#print axioms k2_integral
#print axioms o2_integral
#print axioms pair_integrable
#print axioms pair_integral
end AdS5CFT4.Localization.DefectQuarticCauchy
