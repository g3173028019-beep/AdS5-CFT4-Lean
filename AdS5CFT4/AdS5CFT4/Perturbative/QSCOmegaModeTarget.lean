import AdS5CFT4.Perturbative.QSCOmegaModeGramPositive

/-! Actual weighted measured right-hand side for the constant mode
normal equations. A measurable target may be unbounded near cut
endpoints; the explicit positive weight below ensures all terms
exist without weakening the exact physical zero condition. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix MeasureTheory Set Filter
open scoped ComplexConjugate BigOperators
set_option backward.isDefEq.respectTransparency false

def OmegaTargetGood(a b:ℝ)(ρ:ℝ→ℝ)(v:ℝ→Vec4):Prop:=
  (∀i,Measurable (fun t=>v t i))∧
    (∀t∈Icc a b,∀i,ρ t*‖v t i‖≤1)∧
    ∀t∈Icc a b,ρ t*omegaSizeSq (v t)≤1

def omegaTargetWeight(v:ℝ→Vec4)(t:ℝ):ℝ:=(1+omegaSizeSq (v t))⁻¹

theorem omega_target_weight(g:ℝ)(a b:ℝ)(v:ℝ→Vec4)(V:∀i,Measurable (fun t=>v t i)):
    OmegaWeight a b (omegaTargetWeight v)∧OmegaTargetGood a b (omegaTargetWeight v) v:=by
  have M:Measurable (fun t=>omegaSizeSq (v t)):=by
    unfold omegaSizeSq
    have A(i:Fin 4):Measurable (fun t=>Complex.normSq (v t i)):=by
      simp_rw [Complex.normSq_eq_norm_sq]
      exact (V i).norm.pow_const 2
    simp only [Fin.sum_univ_four]
    exact (((A 0).add (A 1)).add (A 2)).add (A 3)
  have P(t:ℝ):0<1+omegaSizeSq (v t):=by linarith [omega_size_nonneg (v t)]
  constructor
  · refine ⟨(measurable_const.add M).inv,?_⟩
    intro t _
    unfold omegaTargetWeight
    exact ⟨inv_pos.mpr (P t),inv_le_one_of_one_le₀ (by linarith [omega_size_nonneg (v t)])⟩
  · refine ⟨V,?_,?_⟩
    · intro t _ i
      have N:‖v t i‖^2≤omegaSizeSq (v t):=by
        rw [←Complex.normSq_eq_norm_sq]
        exact Finset.single_le_sum (fun j _=>Complex.normSq_nonneg (v t j)) (Finset.mem_univ i)
      unfold omegaTargetWeight
      rw [←div_eq_inv_mul]
      apply (div_le_one (P t)).2
      nlinarith [sq_nonneg (‖v t i‖-1/2)]
    · intro t _
      unfold omegaTargetWeight
      rw [←div_eq_inv_mul]
      exact (div_le_one (P t)).2 (by linarith)

theorem weighted_target_component(a b:ℝ)(ρ:ℝ→ℝ)(W:OmegaWeight a b ρ)(v:ℝ→Vec4)
    (V:OmegaTargetGood a b ρ v)(i:Fin 4):
    IntegrableOn (fun t=>(ρ t:ℂ)*v t i) (Icc a b):=by
  apply (integrable_const (1:ℝ) (μ:=cutMeasure a b)).mono'
  · exact ((Complex.continuous_ofReal.measurable.comp W.1).mul (V.1 i)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc a b) measurableSet_Icc] with t T
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (W.2 t T).1]
    exact V.2.1 t T i

theorem weighted_target_size(a b:ℝ)(ρ:ℝ→ℝ)(W:OmegaWeight a b ρ)(v:ℝ→Vec4)
    (V:OmegaTargetGood a b ρ v):
    IntegrableOn (fun t=>ρ t*omegaSizeSq (v t)) (Icc a b):=by
  apply (integrable_const (1:ℝ) (μ:=cutMeasure a b)).mono'
  · have M:Measurable (fun t=>omegaSizeSq (v t)):=by
      unfold omegaSizeSq
      have A(i:Fin 4):Measurable (fun t=>Complex.normSq (v t i)):=by
        simp_rw [Complex.normSq_eq_norm_sq]
        exact (V.1 i).norm.pow_const 2
      simp only [Fin.sum_univ_four]
      exact (((A 0).add (A 1)).add (A 2)).add (A 3)
    exact (W.1.mul M).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc a b) measurableSet_Icc] with t T
    rw [Real.norm_of_nonneg (mul_nonneg (W.2 t T).1.le (omega_size_nonneg (v t)))]
    exact V.2.2 t T

theorem omega_target_inner_integrable(a b:ℝ)(ρ:ℝ→ℝ)(W:OmegaWeight a b ρ)(v:ℝ→Vec4)
    (V:OmegaTargetGood a b ρ v)(x:ℝ→Vec4)(C:∀i,ContinuousOn (fun t=>x t i) (Icc a b)):
    IntegrableOn (fun t=>(ρ t:ℂ)*omegaInner (x t) (v t)) (Icc a b):=by
  have A(i:Fin 4):IntegrableOn (fun t=>conj (x t i)*((ρ t:ℂ)*v t i)) (Icc a b):=by
    have K:=Complex.continuous_conj.comp_continuousOn (C i)
    obtain ⟨L,E⟩:=isCompact_Icc.exists_bound_of_continuousOn K
    apply (weighted_target_component a b ρ W v V i).bdd_mul (c:=L)
      (K.aestronglyMeasurable measurableSet_Icc)
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc a b) measurableSet_Icc] with t T
    exact E t T
  apply (integrable_finsetSum Finset.univ (fun i _=>A i)).congr
  filter_upwards with t
  unfold omegaInner
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

def omegaTargetMoment(a b:ℝ)(q:ℝ→Vec4)(ρ:ℝ→ℝ)(v:ℝ→Vec4):OmegaCoeff:=
  fun i=>∫t in Icc a b,(ρ t:ℂ)*omegaInner (omegaModeColumn (q t) i) (v t)

theorem omega_target_cross_actual(a b:ℝ)(q:ℝ→Vec4)(C:∀i,ContinuousOn (fun t=>q t i) (Icc a b))
    (ρ:ℝ→ℝ)(W:OmegaWeight a b ρ)(v:ℝ→Vec4)(V:OmegaTargetGood a b ρ v)(c:OmegaCoeff):
    (∫t in Icc a b,(ρ t:ℂ)*omegaInner (omegaModeAction c (q t)) (v t))=
      ∑i:Fin 5,conj (c i)*omegaTargetMoment a b q ρ v i:=by
  have I(i:Fin 5):IntegrableOn (fun t=>conj (c i)*
      ((ρ t:ℂ)*omegaInner (omegaModeColumn (q t) i) (v t))) (Icc a b):=
    (omega_target_inner_integrable a b ρ W v V (fun t=>omegaModeColumn (q t) i)
      (fun k=>omega_mode_column_cont q a b C k i)).const_mul _
  have E:(∫t in Icc a b,(ρ t:ℂ)*omegaInner (omegaModeAction c (q t)) (v t))=
    ∫t in Icc a b,∑i:Fin 5,conj (c i)*((ρ t:ℂ)*omegaInner (omegaModeColumn (q t) i) (v t)):=by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t _
    unfold omegaInner
    simp_rw [omega_modeAction_expansion,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [E,integral_finsetSum _ (fun i _=>I i)]
  simp_rw [integral_const_mul,omegaTargetMoment]

#print axioms omega_target_weight
#print axioms omega_target_cross_actual
end AdS5CFT4.Perturbative.QSC.MixedQ
