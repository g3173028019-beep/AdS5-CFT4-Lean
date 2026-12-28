import AdS5CFT4.Perturbative.NestedGluonFubini

/-! Actual Tr F^L auxiliary Fourier root density from source
Eq.(4.30) and its contribution in Eq.(4.32). The linear
two-density Fourier equations, already thermodynamic, are
explicit physical input. The elimination and all unbounded
integrals here are independently checked. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NestedGluon
open Real MeasureTheory Set Filter BES BES.Cusp AF

def auxiliary(g:ℝ)(ρ:ℝ→ℝ)(t:ℝ):ℝ:=
  fermi t*(ρ t-4*g^2*t*Kact (K0 g) ρ t)

theorem fermi_cont:Continuous fermi:=by
  rw [show fermi=Octagon.logistic from funext fermi_to_logistic]
  exact Octagon.logistic_cont

theorem fermi_bound(t:ℝ):|fermi t|≤1:=by
  have E:0<fermi t:=by unfold fermi;positivity
  rw [abs_of_pos E]
  unfold fermi
  apply (div_le_iff₀ (by positivity)).mpr
  linarith [exp_pos t]

theorem k0_act_cont(g:ℝ){ρ:ℝ→ℝ}(R:IntegrableOn ρ (Ioi 0)):
    Continuous (Kact (K0 g) ρ):=Kact_cont (continuous_K0 g) _ (K0_bound g) R

theorem auxiliary_cont(g:ℝ){ρ:ℝ→ℝ}(C:Continuous ρ)(R:IntegrableOn ρ (Ioi 0)):Continuous (auxiliary g ρ):=by
  unfold auxiliary
  exact fermi_cont.mul (C.sub ((continuous_const.mul continuous_id).mul (k0_act_cont g R)))

theorem fermi_times_density_L1 {ρ:ℝ→ℝ}(R:IntegrableOn ρ (Ioi 0)):
    IntegrableOn (fun s=>fermi s*ρ s) (Ioi 0):=by
  apply R.norm.mono' (fermi_cont.aestronglyMeasurable.mul R.aestronglyMeasurable)
  apply ae_of_all
  intro s
  change ‖fermi s*ρ s‖≤‖ρ s‖
  rw [norm_mul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (fermi_bound _) (norm_nonneg _)).trans_eq (one_mul _)

theorem firstF_act_L1(g:ℝ){ρ:ℝ→ℝ}(R:IntegrableOn ρ (Ioi 0)):
    IntegrableOn (fun s=>firstF s*Kact (K0 g) ρ s) (Ioi 0):=by
  let B:ℝ:=(1/2)*(∫s in Ioi (0:ℝ),‖ρ s‖)
  apply (firstF_L1.const_mul B).mono' ((firstF_cont.mul (k0_act_cont g R)).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s S
  have P:0≤firstF s:=mul_nonneg S.le (by unfold fermi;positivity)
  change ‖firstF s*Kact (K0 g) ρ s‖≤B*firstF s
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg P]
  exact (mul_le_mul_of_nonneg_left (Kact_bound _ (K0_bound g) R s) P).trans_eq (by unfold B;ring)

theorem auxiliary_L1(g:ℝ){ρ:ℝ→ℝ}(R:IntegrableOn ρ (Ioi 0)):
    IntegrableOn (auxiliary g ρ) (Ioi 0):=by
  have E:auxiliary g ρ=fun s=>fermi s*ρ s-4*g^2*(firstF s*Kact (K0 g) ρ s):=by
    funext s
    unfold auxiliary firstF
    ring
  rw [E]
  exact (fermi_times_density_L1 R).sub ((firstF_act_L1 g R).const_mul _)

theorem auxiliary_return(g t:ℝ){ρ:ℝ→ℝ}(C:Continuous ρ)(R:IntegrableOn ρ (Ioi 0)):
    Kact (K1 g) (auxiliary g ρ) t=
      Kact (K1 g) (fun s=>fermi s*ρ s) t-Kact (Kn g) ρ t:=by
  have A:IntegrableOn (fun s=>K1 g t s*(fermi s*ρ s)) (Ioi 0):=
    Kact_L1 (continuous_K1 g) _ (K1_bound g) (fermi_times_density_L1 R) t
  have B:IntegrableOn (fun s=>K1 g t s*(firstF s*Kact (K0 g) ρ s)) (Ioi 0):=
    Kact_L1 (continuous_K1 g) _ (K1_bound g) (firstF_act_L1 g R) t
  have E:(fun s=>K1 g t s*auxiliary g ρ s)=
      fun s=>K1 g t s*(fermi s*ρ s)-4*g^2*(K1 g t s*(firstF s*Kact (K0 g) ρ s)):=by
    funext s
    unfold auxiliary firstF
    ring
  unfold Kact at *
  rw [E,integral_sub A (B.const_mul _),integral_const_mul]
  have F:=actual_nesting_Fubini g t C R
  unfold Kact at F
  rw [F]
  congr 1
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  ring

#print axioms auxiliary_L1
#print axioms auxiliary_return
end AdS5CFT4.Perturbative.NestedGluon
