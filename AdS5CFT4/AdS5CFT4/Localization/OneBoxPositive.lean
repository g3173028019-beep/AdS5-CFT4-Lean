import AdS5CFT4.Localization.OneBoxMass
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! # A uniformly integrable real one-box kernel
Its finite product has no singularity even at coincident Cartan entries.
The union bound controls the true Lebesgue integral by Nπ independently
of the entries, not merely on a spaced-out Cartan configuration. -/
noncomputable section
open MeasureTheory Finset Filter
namespace AdS5CFT4.Localization.OneBox

def profile(x:ℝ):ℝ:=x^2/(1+x^2)
def positiveKernel{N:ℕ}(a:Fin N→ℝ)(x:ℝ):ℝ:=1-∏i:Fin N,profile (x-a i)

theorem profile_nonneg(x:ℝ):0≤profile x:=by unfold profile;positivity
theorem profile_le_one(x:ℝ):profile x≤1:=by
  unfold profile
  apply (div_le_iff₀ (by positivity)).mpr
  linarith
theorem profile_complement(x:ℝ):1-profile x=(1+x^2)⁻¹:=by
  unfold profile
  field_simp
  ring

theorem profile_continuous:Continuous profile:=by
  unfold profile
  exact (continuous_id.pow 2).div (continuous_const.add (continuous_id.pow 2)) (fun x↦by change (1:ℝ)+x^2≠0;positivity)

theorem prod_complement_bound{ι:Type*}(s:Finset ι)(f:ι→ℝ)
    (A:∀i∈s,0≤f i)(B:∀i∈s,f i≤1):
    1 - s.prod f ≤ s.sum (fun i:ι ↦ 1-f i) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | insert i s hi ih=>
    have A':∀j∈s,0≤f j:=fun j J↦A j (mem_insert_of_mem J)
    have B':∀j∈s,f j≤1:=fun j J↦B j (mem_insert_of_mem J)
    have I:=ih A' B'
    have C:0≤1-∏j∈s,f j:=sub_nonneg.mpr (prod_le_one₀ A' B')
    have D:0≤1-f i:=sub_nonneg.mpr (B i (mem_insert_self _ _))
    rw [prod_insert hi,sum_insert hi]
    nlinarith [mul_nonneg C D]

theorem kernel_nonneg{N:ℕ}(a:Fin N→ℝ)(x:ℝ):0≤positiveKernel a x:=by
  unfold positiveKernel
  exact sub_nonneg.mpr (prod_le_one₀ (fun i _↦profile_nonneg _) (fun i _↦profile_le_one _))

theorem kernel_bound{N:ℕ}(a:Fin N→ℝ)(x:ℝ):positiveKernel a x≤
    ∑i:Fin N,(1+(x-a i)^2)⁻¹:=by
  unfold positiveKernel
  rw [←sum_congr rfl (fun i _↦profile_complement (x-a i))]
  exact prod_complement_bound _ _ (fun i _↦profile_nonneg _) (fun i _↦profile_le_one _)

theorem kernel_continuous{N:ℕ}(a:Fin N→ℝ):Continuous (positiveKernel a):=by
  unfold positiveKernel
  have H:Continuous (fun x:ℝ↦∏i:Fin N,profile (x-a i)):=continuous_finsetProd univ
    (fun i _↦profile_continuous.comp (continuous_id.sub continuous_const))
  exact continuous_const.sub H

theorem lorentz_integrable(b:ℝ):Integrable (fun x:ℝ↦(1+(x-b)^2)⁻¹):=
  integrable_inv_one_add_sq.comp_sub_right b

theorem lorentz_integral(b:ℝ):(∫x:ℝ,(1+(x-b)^2)⁻¹)=Real.pi:=by
  change (∫x:ℝ,(fun u:ℝ↦(1+u^2)⁻¹) (x-b))=Real.pi
  exact (integral_sub_right_eq_self (μ:=volume) (fun x:ℝ↦(1+x^2)⁻¹) b).trans integral_univ_inv_one_add_sq

theorem kernel_integrable{N:ℕ}(a:Fin N→ℝ):Integrable (positiveKernel a):=by
  have H:=integrable_finsetSum (s:=(univ:Finset (Fin N))) (f:=fun (i:Fin N) (x:ℝ)↦(1+(x-a i)^2)⁻¹)
    (fun i _↦lorentz_integrable (a i))
  apply H.mono' (kernel_continuous a).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (kernel_nonneg a x)]
  simpa using kernel_bound a x

theorem kernel_mass_bound{N:ℕ}(a:Fin N→ℝ):
    0≤(∫x:ℝ,positiveKernel a x) ∧ (∫x:ℝ,positiveKernel a x)≤N*Real.pi:=by
  refine ⟨integral_nonneg (kernel_nonneg a),?_⟩
  calc
    (∫x:ℝ,positiveKernel a x)≤∫x:ℝ,∑i:Fin N,(1+(x-a i)^2)⁻¹:=
      integral_mono (kernel_integrable a) (integrable_finsetSum _ (fun i _↦lorentz_integrable (a i)))
        (kernel_bound a)
    _=N*Real.pi:=by
      rw [integral_finsetSum _ (fun i _↦lorentz_integrable (a i))]
      simp [lorentz_integral]

#print axioms kernel_mass_bound
end AdS5CFT4.Localization.OneBox
