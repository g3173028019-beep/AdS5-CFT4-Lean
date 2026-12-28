import AdS5CFT4.Perturbative.QSCOmegaModeLoss

/-! Exact elimination of the five constant zero-mode unknowns by the
actual measured normal equations. Pythagoras follows from the
literal weighted cut integral; the strict Gram result supplies
the unique minimizer rather than an assumed numerical inverse. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix MeasureTheory Set Filter
open scoped ComplexConjugate BigOperators
set_option backward.isDefEq.respectTransparency false

def omegaModeFit(a b:ℝ)(q:ℝ→Vec4)(ρ:ℝ→ℝ)(v:ℝ→Vec4):OmegaCoeff:=
  (omegaModeGram a b q ρ)⁻¹*ᵥomegaTargetMoment a b q ρ v

theorem omega_mode_normal_equation(a b:ℝ)(q:ℝ→Vec4)(C:∀i,ContinuousOn (fun t=>q t i) (Icc a b))
    (I:CutIndependent q a b)(ρ:ℝ→ℝ)(W:OmegaWeight a b ρ)(v:ℝ→Vec4):
    omegaModeGram a b q ρ*ᵥomegaModeFit a b q ρ v=omegaTargetMoment a b q ρ v:=by
  unfold omegaModeFit
  rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (omega_mode_gram_det a b q C I ρ W)),one_mulVec]

theorem omega_mode_bilinear_integrable(a b:ℝ)(q:ℝ→Vec4)
    (C:∀i,ContinuousOn (fun t=>q t i) (Icc a b))(ρ:ℝ→ℝ)(W:OmegaWeight a b ρ)(c d:OmegaCoeff):
    IntegrableOn (fun t=>(ρ t:ℂ)*omegaInner (omegaModeAction c (q t)) (omegaModeAction d (q t))) (Icc a b):=by
  apply omega_weighted_cont_integrable a b ρ W
  unfold omegaInner
  have K(i:Fin 4):ContinuousOn (fun t=>conj (omegaModeAction c (q t) i)*omegaModeAction d (q t) i) (Icc a b):=
    (Complex.continuous_conj.comp_continuousOn (omega_mode_action_cont q a b C c i)).mul
      (omega_mode_action_cont q a b C d i)
  simp only [Fin.sum_univ_four]
  exact (((K 0).add (K 1)).add (K 2)).add (K 3)

theorem omega_mode_residual_inner(a b:ℝ)(q:ℝ→Vec4)(C:∀i,ContinuousOn (fun t=>q t i) (Icc a b))
    (ρ:ℝ→ℝ)(W:OmegaWeight a b ρ)(v:ℝ→Vec4)(V:OmegaTargetGood a b ρ v)(c d:OmegaCoeff):
    IntegrableOn (fun t=>(ρ t:ℂ)*omegaInner (omegaModeAction d (q t)) (omegaModeAction c (q t)-v t)) (Icc a b)∧
      (∫t in Icc a b,(ρ t:ℂ)*omegaInner (omegaModeAction d (q t)) (omegaModeAction c (q t)-v t))=
        omegaGramForm (omegaModeGram a b q ρ) d c-∑i:Fin 5,conj (d i)*omegaTargetMoment a b q ρ v i:=by
  have A:=omega_mode_bilinear_integrable a b q C ρ W d c
  have B:=omega_target_inner_integrable a b ρ W v V _ (omega_mode_action_cont q a b C d)
  have E:∀t,(ρ t:ℂ)*omegaInner (omegaModeAction d (q t)) (omegaModeAction c (q t)-v t)=
      (ρ t:ℂ)*omegaInner (omegaModeAction d (q t)) (omegaModeAction c (q t))-
      (ρ t:ℂ)*omegaInner (omegaModeAction d (q t)) (v t):=by
    intro t
    rw [omega_inner_sub_right,mul_sub]
  refine ⟨(A.sub B).congr (ae_of_all _ (fun t=>(E t).symm)),?_⟩
  simp_rw [E]
  rw [integral_sub A B,←omega_gram_form_actual a b q C ρ W,
    omega_target_cross_actual a b q C ρ W v V d]

theorem omega_mode_fit_orthogonal(a b:ℝ)(q:ℝ→Vec4)(C:∀i,ContinuousOn (fun t=>q t i) (Icc a b))
    (I:CutIndependent q a b)(ρ:ℝ→ℝ)(W:OmegaWeight a b ρ)(v:ℝ→Vec4)(V:OmegaTargetGood a b ρ v)(d:OmegaCoeff):
    (∫t in Icc a b,(ρ t:ℂ)*omegaInner (omegaModeAction d (q t))
      (omegaModeAction (omegaModeFit a b q ρ v) (q t)-v t))=0:=by
  rw [(omega_mode_residual_inner a b q C ρ W v V _ d).2]
  unfold omegaGramForm
  rw [omega_mode_normal_equation a b q C I ρ W v,sub_self]

theorem omega_loss_split_pointwise(q v:Vec4)(ρ:ℝ)(c d:OmegaCoeff):
    ρ*omegaSizeSq (omegaModeAction c q-v)=
      ρ*omegaSizeSq (omegaModeAction (c-d) q)+ρ*omegaSizeSq (omegaModeAction d q-v)+
        2*((ρ:ℂ)*omegaInner (omegaModeAction (c-d) q) (omegaModeAction d q-v)).re:=by
  rw [omega_mode_action_sub]
  have E:omegaModeAction c q-v=(omegaModeAction c q-omegaModeAction d q)+(omegaModeAction d q-v):=by abel
  nth_rw 1 [E,omega_size_add]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem omega_mode_fit_pythagoras(a b:ℝ)(q:ℝ→Vec4)(C:∀i,ContinuousOn (fun t=>q t i) (Icc a b))
    (I:CutIndependent q a b)(ρ:ℝ→ℝ)(W:OmegaWeight a b ρ)(v:ℝ→Vec4)(V:OmegaTargetGood a b ρ v)(c:OmegaCoeff):
    omegaModeLoss a b q ρ v c=omegaModeLoss a b q ρ v (omegaModeFit a b q ρ v)+
      omegaModeEnergy a b q ρ (c-omegaModeFit a b q ρ v):=by
  let d:=omegaModeFit a b q ρ v
  have A:=omega_weighted_norm_integrable a b q C ρ W (c-d)
  have B:=omega_loss_integrable a b q C ρ W v V d
  have J:IntegrableOn (fun t=>(ρ t:ℂ)*omegaInner (omegaModeAction (c-d) (q t))
      (omegaModeAction d (q t)-v t)) (Icc a b):=
    (omega_mode_residual_inner a b q C ρ W v V d (c-d)).1
  have R:IntegrableOn (fun t=>((ρ t:ℂ)*omegaInner (omegaModeAction (c-d) (q t))
      (omegaModeAction d (q t)-v t)).re) (Icc a b):=J.re
  unfold omegaModeLoss omegaModeEnergy
  change (∫t in Icc a b,ρ t*omegaSizeSq (omegaModeAction c (q t)-v t))=
    (∫t in Icc a b,ρ t*omegaSizeSq (omegaModeAction d (q t)-v t))+
      ∫t in Icc a b,ρ t*omegaSizeSq (omegaModeAction (c-d) (q t))
  simp_rw [omega_loss_split_pointwise (q _) (v _) (ρ _) c d]
  let fA:ℝ→ℝ:=fun t=>ρ t*omegaSizeSq (omegaModeAction (c-d) (q t))
  let fB:ℝ→ℝ:=fun t=>ρ t*omegaSizeSq (omegaModeAction d (q t)-v t)
  let fR:ℝ→ℝ:=fun t=>((ρ t:ℂ)*omegaInner (omegaModeAction (c-d) (q t))
    (omegaModeAction d (q t)-v t)).re
  have AA:Integrable fA (cutMeasure a b):=A
  have BB:Integrable fB (cutMeasure a b):=B
  have RR:Integrable fR (cutMeasure a b):=R
  change (∫t,(fA+fB) t+2*fR t ∂cutMeasure a b)=
    (∫t,fB t ∂cutMeasure a b)+∫t,fA t ∂cutMeasure a b
  rw [integral_add (AA.add BB) (RR.const_mul (2:ℝ))]
  simp only [Pi.add_apply]
  rw [integral_add AA BB,integral_const_mul]
  have Z:(∫t,fR t ∂cutMeasure a b)=0:=by
    unfold fR
    have E0:(∫t in Icc a b,((ρ t:ℂ)*omegaInner (omegaModeAction (c-d) (q t))
      (omegaModeAction d (q t)-v t)).re)=
      (∫t in Icc a b,(ρ t:ℂ)*omegaInner (omegaModeAction (c-d) (q t))
        (omegaModeAction d (q t)-v t)).re:=integral_re J
    change (∫t in Icc a b,((ρ t:ℂ)*omegaInner (omegaModeAction (c-d) (q t))
      (omegaModeAction d (q t)-v t)).re)=0
    rw [E0,omega_mode_fit_orthogonal a b q C I ρ W v V (c-d)]
    exact Complex.zero_re
  rw [Z,mul_zero,add_zero,add_comm]

theorem omega_mode_fit_unique(a b:ℝ)(q:ℝ→Vec4)(C:∀i,ContinuousOn (fun t=>q t i) (Icc a b))
    (I:CutIndependent q a b)(ρ:ℝ→ℝ)(W:OmegaWeight a b ρ)(v:ℝ→Vec4)(V:OmegaTargetGood a b ρ v)(c:OmegaCoeff)
    (N:c≠omegaModeFit a b q ρ v):
    omegaModeLoss a b q ρ v (omegaModeFit a b q ρ v)<omegaModeLoss a b q ρ v c:=by
  rw [omega_mode_fit_pythagoras a b q C I ρ W v V c]
  let d:=c-omegaModeFit a b q ρ v
  have B:0≤omegaModeEnergy a b q ρ d:=omega_mode_energy_nonneg a b q ρ W d
  have Z:omegaModeEnergy a b q ρ d≠0:=by
    intro E
    have H:=omega_mode_energy_zero a b q C I ρ W d E
    exact N (sub_eq_zero.mp H)
  exact lt_add_of_pos_right _ (lt_of_le_of_ne B (Ne.symm Z))

theorem omega_mode_fit_zero_iff(a b:ℝ)(q:ℝ→Vec4)(C:∀i,ContinuousOn (fun t=>q t i) (Icc a b))
    (I:CutIndependent q a b)(ρ:ℝ→ℝ)(W:OmegaWeight a b ρ)(v:ℝ→Vec4)(V:OmegaTargetGood a b ρ v)
    (T:∀i,ContinuousOn (fun t=>v t i) (Ioo a b)):
    omegaModeLoss a b q ρ v (omegaModeFit a b q ρ v)=0↔
      ∃c:OmegaCoeff,∀t∈Ioo a b,omegaModeAction c (q t)=v t:=by
  constructor
  · intro H
    exact ⟨_,(omega_loss_zero_iff_cut a b q C ρ W v V T _).mp H⟩
  · rintro ⟨c,H⟩
    have K:omegaModeLoss a b q ρ v c=0:=(omega_loss_zero_iff_cut a b q C ρ W v V T c).mpr H
    rw [omega_mode_fit_pythagoras a b q C I ρ W v V] at K
    have B:=omega_loss_nonneg a b q ρ W v (omegaModeFit a b q ρ v)
    have A:=omega_mode_energy_nonneg a b q ρ W (c-omegaModeFit a b q ρ v)
    linarith

#print axioms omega_mode_fit_pythagoras
#print axioms omega_mode_fit_unique
#print axioms omega_mode_fit_zero_iff
end AdS5CFT4.Perturbative.QSC.MixedQ
