import AdS5CFT4.Perturbative.QSCOmegaModeGram
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Strict positivity of the original measured zero-mode Gram,
with no assumption of sampled nondegeneracy. A vanishing weighted
norm forces actual continuous mode action to vanish on the open
cut, and then genuine analytic Q independence forces mode zero. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix MeasureTheory Set Filter
open scoped ComplexConjugate BigOperators
set_option backward.isDefEq.respectTransparency false

theorem omega_size_nonneg(x:Vec4):0≤omegaSizeSq x:=
  Finset.sum_nonneg (fun i _=>Complex.normSq_nonneg _)

theorem omega_size_zero(x:Vec4)(H:omegaSizeSq x=0):x=0:=by
  funext i
  exact Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _=>Complex.normSq_nonneg (x j))).mp H i (Finset.mem_univ _))

def omegaModeEnergy(a b:ℝ)(q:ℝ→Vec4)(ρ:ℝ→ℝ)(c:OmegaCoeff):ℝ:=
  ∫t in Icc a b,ρ t*omegaSizeSq (omegaModeAction c (q t))

theorem omega_weighted_norm_integrable(a b:ℝ)(q:ℝ→Vec4)(C:∀i,ContinuousOn (fun t=>q t i) (Icc a b))
    (ρ:ℝ→ℝ)(W:OmegaWeight a b ρ)(c:OmegaCoeff):
    IntegrableOn (fun t=>ρ t*omegaSizeSq (omegaModeAction c (q t))) (Icc a b):=by
  have K(i:Fin 4):ContinuousOn (fun t=>Complex.normSq (omegaModeAction c (q t) i)) (Icc a b):=by
    simp_rw [Complex.normSq_eq_norm_sq]
    exact (omega_mode_action_cont q a b C c i).norm.pow 2
  have A:ContinuousOn (fun t=>omegaSizeSq (omegaModeAction c (q t))) (Icc a b):=by
    unfold omegaSizeSq
    simp only [Fin.sum_univ_four]
    exact (((K 0).add (K 1)).add (K 2)).add (K 3)
  apply A.integrableOn_Icc.bdd_mul (c:=1) W.1.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc a b) measurableSet_Icc] with t T
  rw [Real.norm_eq_abs,abs_of_pos (W.2 t T).1]
  exact (W.2 t T).2

theorem omega_mode_energy_eq_gram(a b:ℝ)(q:ℝ→Vec4)(C:∀i,ContinuousOn (fun t=>q t i) (Icc a b))
    (ρ:ℝ→ℝ)(W:OmegaWeight a b ρ)(c:OmegaCoeff):
    omegaGramForm (omegaModeGram a b q ρ) c c=(omegaModeEnergy a b q ρ c:ℂ):=by
  rw [omega_gram_form_actual a b q C ρ W c c]
  unfold omegaModeEnergy
  simp_rw [omega_inner_self,←Complex.ofReal_mul]
  exact integral_complex_ofReal

theorem omega_mode_energy_nonneg(a b:ℝ)(q:ℝ→Vec4)(ρ:ℝ→ℝ)(W:OmegaWeight a b ρ)(c:OmegaCoeff):
    0≤omegaModeEnergy a b q ρ c:=by
  apply setIntegral_nonneg measurableSet_Icc
  intro t T
  exact mul_nonneg (W.2 t T).1.le (omega_size_nonneg _)

theorem omega_mode_energy_zero(a b:ℝ)(q:ℝ→Vec4)(C:∀i,ContinuousOn (fun t=>q t i) (Icc a b))
    (I:CutIndependent q a b)
    (ρ:ℝ→ℝ)(W:OmegaWeight a b ρ)(c:OmegaCoeff)
    (H:omegaModeEnergy a b q ρ c=0):c=0:=by
  have N:∀ᵐ t ∂cutMeasure a b,0≤ρ t*omegaSizeSq (omegaModeAction c (q t)):=by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc a b) measurableSet_Icc] with t T
    exact mul_nonneg (W.2 t T).1.le (omega_size_nonneg _)
  have E: (fun t=>ρ t*omegaSizeSq (omegaModeAction c (q t))) =ᵐ[cutMeasure a b] 0:=
    (integral_eq_zero_iff_of_nonneg_ae N (omega_weighted_norm_integrable a b q C ρ W c)).mp H
  have Z:∀ᵐ t ∂cutMeasure a b,omegaModeAction c (q t)=0:=by
    filter_upwards [E,ae_restrict_mem (μ:=volume) (s:=Icc a b) measurableSet_Icc] with t K T
    exact omega_size_zero _ ((mul_eq_zero.mp K).resolve_left (W.2 t T).1.ne')
  change ∀ᵐ t ∂volume.restrict (Icc a b),omegaModeAction c (q t)=0 at Z
  rw [←restrict_Ioo_eq_restrict_Icc] at Z
  apply omega_mode_action_kernel q a b I c
  intro t T
  funext i
  have Y:(fun s=>omegaModeAction c (q s) i)=ᵐ[volume.restrict (Ioo a b)] 0:=by
    filter_upwards [Z] with s H
    exact congrFun H i
  exact Measure.eqOn_open_of_ae_eq Y isOpen_Ioo
    ((omega_mode_action_cont q a b C c i).mono Ioo_subset_Icc_self) continuousOn_const T

theorem omega_mode_gram_positive(a b:ℝ)(q:ℝ→Vec4)(C:∀i,ContinuousOn (fun t=>q t i) (Icc a b))
    (I:CutIndependent q a b)(ρ:ℝ→ℝ)(W:OmegaWeight a b ρ)(c:OmegaCoeff)(N:c≠0):
    0<(omegaGramForm (omegaModeGram a b q ρ) c c).re:=by
  rw [omega_mode_energy_eq_gram a b q C ρ W,Complex.ofReal_re]
  exact lt_of_le_of_ne (omega_mode_energy_nonneg a b q ρ W c)
    (fun H=>N (omega_mode_energy_zero a b q C I ρ W c H.symm))

theorem omega_mode_gram_det(a b:ℝ)(q:ℝ→Vec4)(C:∀i,ContinuousOn (fun t=>q t i) (Icc a b))
    (I:CutIndependent q a b)(ρ:ℝ→ℝ)(W:OmegaWeight a b ρ):det (omegaModeGram a b q ρ)≠0:=by
  let G:=omegaModeGram a b q ρ
  have K(c:OmegaCoeff)(H:G*ᵥc=0):c=0:=by
    by_contra N
    have P:=omega_mode_gram_positive a b q C I ρ W c N
    change 0<(omegaGramForm G c c).re at P
    unfold omegaGramForm at P
    rw [H] at P
    simp at P
  have A:Function.Injective (fun c:OmegaCoeff=>G*ᵥc):=by
    intro c d E
    change G*ᵥc=G*ᵥd at E
    have H:G*ᵥ(c-d)=0:=by rw [mulVec_sub,E,sub_self]
    exact sub_eq_zero.mp (K (c-d) H)
  exact isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det G).mp (mulVec_injective_iff_isUnit.mp A))

#print axioms omega_mode_gram_positive
#print axioms omega_mode_gram_det
end AdS5CFT4.Perturbative.QSC.MixedQ
