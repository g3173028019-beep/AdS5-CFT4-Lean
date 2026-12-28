import AdS5CFT4.Perturbative.QSCOmegaModeTarget

/-! Genuine weighted cut loss for the physical constant-mode
equation, its absolute integrability, and the exact zero/physical
residual equivalence in measured sense. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix MeasureTheory Set Filter
open scoped ComplexConjugate BigOperators
set_option backward.isDefEq.respectTransparency false

theorem omega_inner_sub_right(x y z:Vec4):omegaInner x (y-z)=omegaInner x y-omegaInner x z:=by
  unfold omegaInner
  simp [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem omega_size_sub(x y:Vec4):
    omegaSizeSq (x-y)=omegaSizeSq x+omegaSizeSq y-2*(omegaInner x y).re:=by
  unfold omegaSizeSq omegaInner
  simp only [Pi.sub_apply,Complex.normSq_sub,Fin.sum_univ_four,Complex.add_re,
    Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem omega_size_add(x y:Vec4):
    omegaSizeSq (x+y)=omegaSizeSq x+omegaSizeSq y+2*(omegaInner x y).re:=by
  unfold omegaSizeSq omegaInner
  simp only [Pi.add_apply,Complex.normSq_add,Fin.sum_univ_four,Complex.add_re,
    Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem omega_mode_action_sub(c d:OmegaCoeff)(q:Vec4):
    omegaModeAction (c-d) q=omegaModeAction c q-omegaModeAction d q:=by
  funext i
  change omegaModeAction (c-d) q i=omegaModeAction c q i-omegaModeAction d q i
  simp [omega_modeAction_expansion,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

def omegaModeLoss(a b:ℝ)(q:ℝ→Vec4)(ρ:ℝ→ℝ)(v:ℝ→Vec4)(c:OmegaCoeff):ℝ:=
  ∫t in Icc a b,ρ t*omegaSizeSq (omegaModeAction c (q t)-v t)

theorem omega_weighted_size_sub(ρ:ℝ)(x y:Vec4):
    ρ*omegaSizeSq (x-y)=ρ*omegaSizeSq x+ρ*omegaSizeSq y-2*((ρ:ℂ)*omegaInner x y).re:=by
  rw [omega_size_sub,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem omega_loss_integrable(a b:ℝ)(q:ℝ→Vec4)(C:∀i,ContinuousOn (fun t=>q t i) (Icc a b))
    (ρ:ℝ→ℝ)(W:OmegaWeight a b ρ)(v:ℝ→Vec4)(V:OmegaTargetGood a b ρ v)(c:OmegaCoeff):
    IntegrableOn (fun t=>ρ t*omegaSizeSq (omegaModeAction c (q t)-v t)) (Icc a b):=by
  have A:=omega_weighted_norm_integrable a b q C ρ W c
  have B:=weighted_target_size a b ρ W v V
  have K:=omega_target_inner_integrable a b ρ W v V _ (omega_mode_action_cont q a b C c)
  have R:IntegrableOn (fun t=>((ρ t:ℂ)*omegaInner (omegaModeAction c (q t)) (v t)).re) (Icc a b):=K.re
  apply ((A.add B).sub (R.const_mul (2:ℝ))).congr
  filter_upwards with t
  exact (omega_weighted_size_sub (ρ t) _ _).symm

theorem omega_loss_nonneg(a b:ℝ)(q:ℝ→Vec4)(ρ:ℝ→ℝ)(W:OmegaWeight a b ρ)(v:ℝ→Vec4)(c:OmegaCoeff):
    0≤omegaModeLoss a b q ρ v c:=by
  apply setIntegral_nonneg measurableSet_Icc
  intro t T
  exact mul_nonneg (W.2 t T).1.le (omega_size_nonneg _)

theorem omega_loss_zero_iff_ae(a b:ℝ)(q:ℝ→Vec4)(C:∀i,ContinuousOn (fun t=>q t i) (Icc a b))
    (ρ:ℝ→ℝ)(W:OmegaWeight a b ρ)(v:ℝ→Vec4)(V:OmegaTargetGood a b ρ v)(c:OmegaCoeff):
    omegaModeLoss a b q ρ v c=0 ↔
      (fun t=>omegaModeAction c (q t))=ᵐ[cutMeasure a b] v:=by
  have N:∀ᵐt ∂cutMeasure a b,0≤ρ t*omegaSizeSq (omegaModeAction c (q t)-v t):=by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc a b) measurableSet_Icc] with t T
    exact mul_nonneg (W.2 t T).1.le (omega_size_nonneg _)
  unfold omegaModeLoss
  rw [integral_eq_zero_iff_of_nonneg_ae N (omega_loss_integrable a b q C ρ W v V c)]
  constructor
  · intro E
    filter_upwards [E,ae_restrict_mem (μ:=volume) (s:=Icc a b) measurableSet_Icc] with t K T
    exact sub_eq_zero.mp (omega_size_zero _ ((mul_eq_zero.mp K).resolve_left (W.2 t T).1.ne'))
  · intro E
    filter_upwards [E] with t T
    rw [T,sub_self]
    simp [omegaSizeSq]

theorem omega_loss_zero_iff_cut(a b:ℝ)(q:ℝ→Vec4)(C:∀i,ContinuousOn (fun t=>q t i) (Icc a b))
    (ρ:ℝ→ℝ)(W:OmegaWeight a b ρ)(v:ℝ→Vec4)(V:OmegaTargetGood a b ρ v)
    (T:∀i,ContinuousOn (fun t=>v t i) (Ioo a b))(c:OmegaCoeff):
    omegaModeLoss a b q ρ v c=0↔∀t∈Ioo a b,omegaModeAction c (q t)=v t:=by
  rw [omega_loss_zero_iff_ae a b q C ρ W v V c]
  change (fun t=>omegaModeAction c (q t))=ᵐ[volume.restrict (Icc a b)] v↔_
  rw [←restrict_Ioo_eq_restrict_Icc]
  constructor
  · intro J t X
    funext i
    have E:(fun t=>omegaModeAction c (q t) i)=ᵐ[volume.restrict (Ioo a b)] (fun t=>v t i):=by
      filter_upwards [J] with t H
      exact congrFun H i
    exact Measure.eqOn_open_of_ae_eq E isOpen_Ioo
      ((omega_mode_action_cont q a b C c i).mono Ioo_subset_Icc_self) (T i) X
  · intro J
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo a b) measurableSet_Ioo] with t T
    exact J t T

#print axioms omega_loss_zero_iff_ae
#print axioms omega_loss_zero_iff_cut
end AdS5CFT4.Perturbative.QSC.MixedQ
