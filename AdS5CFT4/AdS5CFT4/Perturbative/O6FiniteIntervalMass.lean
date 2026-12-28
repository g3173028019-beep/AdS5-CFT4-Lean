import AdS5CFT4.Perturbative.O6PositiveKernel
import AdS5CFT4.Perturbative.O6DiluteOperator

/-! On every finite positive Fermi rapidity interval the genuinely
positive unit-mass physical kernel loses a strictly positive tail.
This is a true uniform continuum sup contraction and not a small
cutoff criterion obtained by simply bounding the kernel maximum. -/
noncomputable section
namespace AdS5CFT4.Perturbative.O6Dilute
open Real Set MeasureTheory Filter
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace
local instance finiteDomainMass:IsFiniteMeasure (volume:Measure Domain):=
  ⟨by rw [real_domain_volume];norm_num⟩

def intervalMass(B:ℝ):ℝ:=∫q in Icc (-2*B) (2*B),kernel q

theorem intervalMass_nonneg(B:ℝ):0≤ intervalMass B:=
  integral_nonneg (fun x=>(physical_kernel_positive x).le)

theorem missing_mass_positive(B:ℝ):0<∫q in (Icc (-2*B) (2*B))ᶜ,kernel q:=by
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ (fun x=>(physical_kernel_positive x).le)) physical_kernel_L1.integrableOn).2
  have E:Function.support kernel=univ:=by
    ext x
    simp [Function.mem_support,(physical_kernel_positive x).ne']
  rw [E,univ_inter]
  have S:Icc (2*B+1) (2*B+2) ⊆ (Icc (-2*B) (2*B))ᶜ:=by
    intro x H J
    have P:=H.1
    have Q:=J.2
    linarith
  have H:=measure_mono (μ:=volume) S
  rw [Real.volume_Icc,show 2*B+2-(2*B+1)=1 by ring,ENNReal.ofReal_one] at H
  exact lt_of_lt_of_le zero_lt_one H

theorem intervalMass_lt_one(B:ℝ):intervalMass B<1:=by
  have H:=integral_add_compl (s:=Icc (-2*B) (2*B)) measurableSet_Icc physical_kernel_L1
  rw [physical_kernel_mass] at H
  change intervalMass B+(∫q in (Icc (-2*B) (2*B))ᶜ,kernel q)=1 at H
  linarith [missing_mass_positive B]

theorem rescale_row_mass {B:ℝ}(P:0<B)(x:Domain):
    B*∫y:Domain,kernel (B*((x:ℝ)-(y:ℝ)))=
      ∫u in Icc (B*(x:ℝ)-B) (B*(x:ℝ)+B),kernel u:=by
  rw [integral_subtype measurableSet_Icc (fun y:ℝ=>kernel (B*((x:ℝ)-y))),
    integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num:-1≤(1:ℝ))]
  let h:ℝ→ℝ:=fun z=>kernel (B*(x:ℝ)-z)
  have E:(fun y:ℝ=>kernel (B*((x:ℝ)-y)))=fun y=>h (B*y):=by
    funext y
    unfold h
    rw [mul_sub]
  rw [E,intervalIntegral.integral_comp_mul_left h P.ne',smul_eq_mul,
    ←mul_assoc,mul_inv_cancel₀ P.ne',one_mul,mul_neg,mul_one]
  unfold h
  rw [intervalIntegral.integral_comp_sub_left,
    sub_neg_eq_add,
    intervalIntegral.integral_of_le (by linarith),
    ←integral_Icc_eq_integral_Ioc]

theorem row_mass_bound {B:ℝ}(P:0<B)(x:Domain):
    B*∫y:Domain,kernel (B*((x:ℝ)-(y:ℝ)))≤ intervalMass B:=by
  rw [rescale_row_mass P]
  unfold intervalMass
  apply setIntegral_mono_set physical_kernel_L1.integrableOn
    (ae_of_all _ (fun x=>(physical_kernel_positive x).le))
  apply ae_of_all
  intro u H
  have HX:=x.property
  constructor
  · have E:=mul_le_mul_of_nonneg_left HX.1 P.le
    linarith [H.1]
  · have E:=mul_le_mul_of_nonneg_left HX.2 P.le
    linarith [H.2]

#print axioms intervalMass_lt_one
#print axioms rescale_row_mass
#print axioms row_mass_bound
end AdS5CFT4.Perturbative.O6Dilute
