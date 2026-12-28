import AdS5CFT4.Perturbative.QSCOmegaModeInjectivity

/-! Actual measured five-mode normal Gram on the physical rapidity
short cut. The matrix is the finite contraction of the original χQ
column functions, not a sampled condition matrix. A positive bounded
weight is allowed; exact zeros do not depend on its choice. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix MeasureTheory Set
open scoped ComplexConjugate BigOperators
set_option backward.isDefEq.respectTransparency false

abbrev OmegaGram:=Matrix (Fin 5) (Fin 5) ℂ

def omegaInner(x y:Vec4):ℂ:=∑i:Fin 4,conj (x i)*y i
def omegaSizeSq(x:Vec4):ℝ:=∑i:Fin 4,Complex.normSq (x i)

theorem omega_inner_self(x:Vec4):omegaInner x x=(omegaSizeSq x:ℂ):=by
  unfold omegaInner omegaSizeSq
  push_cast
  simp [Complex.normSq_eq_conj_mul_self]

theorem omega_inner_symm(x y:Vec4):conj (omegaInner x y)=omegaInner y x:=by
  unfold omegaInner
  simp only [map_sum,map_mul,conj_conj]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem omega_inner_expansion(q:Vec4)(c d:OmegaCoeff):
    omegaInner (omegaModeAction c q) (omegaModeAction d q)=
      ∑i:Fin 5,∑j:Fin 5,conj (c i)*d j*omegaInner (omegaModeColumn q i) (omegaModeColumn q j):=by
  unfold omegaInner
  simp_rw [omega_modeAction_expansion,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

def omegaModeGram(a b:ℝ)(q:ℝ→Vec4)(ρ:ℝ→ℝ):OmegaGram:=
  fun i j=>∫t in Icc a b,(ρ t:ℂ)*omegaInner (omegaModeColumn (q t) i) (omegaModeColumn (q t) j)

def omegaGramForm(G:OmegaGram)(c d:OmegaCoeff):ℂ:=∑i:Fin 5,conj (c i)*(G*ᵥd) i

def OmegaWeight(a b:ℝ)(ρ:ℝ→ℝ):Prop:=Measurable ρ∧∀t∈Icc a b,0<ρ t∧ρ t≤1

theorem omega_weighted_cont_integrable(a b:ℝ)(ρ:ℝ→ℝ)(W:OmegaWeight a b ρ)
    (f:ℝ→ℂ)(C:ContinuousOn f (Icc a b)):
    IntegrableOn (fun t=>(ρ t:ℂ)*f t) (Icc a b):=by
  apply C.integrableOn_Icc.bdd_mul (c:=1)
    (Complex.continuous_ofReal.measurable.comp W.1).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc a b) measurableSet_Icc] with t T
  change ‖(ρ t:ℂ)‖≤1
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (W.2 t T).1]
  exact (W.2 t T).2

theorem omega_gram_entry_integrable(a b:ℝ)(q:ℝ→Vec4)(C:∀i,ContinuousOn (fun t=>q t i) (Icc a b))
    (ρ:ℝ→ℝ)(W:OmegaWeight a b ρ)(i j:Fin 5):
    IntegrableOn (fun t=>(ρ t:ℂ)*omegaInner (omegaModeColumn (q t) i) (omegaModeColumn (q t) j)) (Icc a b):=by
  apply omega_weighted_cont_integrable a b ρ W
  unfold omegaInner
  have A(k:Fin 4):ContinuousOn (fun t=>conj (omegaModeColumn (q t) i k)*omegaModeColumn (q t) j k) (Icc a b):=
    (Complex.continuous_conj.comp_continuousOn (omega_mode_column_cont q a b C k i)).mul
      (omega_mode_column_cont q a b C k j)
  simp only [Fin.sum_univ_four]
  exact (((A 0).add (A 1)).add (A 2)).add (A 3)

theorem omega_gram_form_expansion(G:OmegaGram)(c d:OmegaCoeff):
    omegaGramForm G c d=∑i:Fin 5,∑j:Fin 5,conj (c i)*d j*G i j:=by
  unfold omegaGramForm
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem omega_gram_form_actual(a b:ℝ)(q:ℝ→Vec4)(C:∀i,ContinuousOn (fun t=>q t i) (Icc a b))
    (ρ:ℝ→ℝ)(W:OmegaWeight a b ρ)(c d:OmegaCoeff):
    omegaGramForm (omegaModeGram a b q ρ) c d=
      ∫t in Icc a b,(ρ t:ℂ)*omegaInner (omegaModeAction c (q t)) (omegaModeAction d (q t)):=by
  have I(i j:Fin 5):IntegrableOn (fun t=>conj (c i)*d j*
      ((ρ t:ℂ)*omegaInner (omegaModeColumn (q t) i) (omegaModeColumn (q t) j))) (Icc a b):=
    (omega_gram_entry_integrable a b q C ρ W i j).const_mul _
  have E:(∫t in Icc a b,(ρ t:ℂ)*omegaInner (omegaModeAction c (q t)) (omegaModeAction d (q t)))=
    ∫t in Icc a b,∑i:Fin 5,∑j:Fin 5,conj (c i)*d j*
      ((ρ t:ℂ)*omegaInner (omegaModeColumn (q t) i) (omegaModeColumn (q t) j)):=by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t _
    dsimp only
    rw [omega_inner_expansion]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [E,omega_gram_form_expansion,
    integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>I i j))]
  simp_rw [integral_finsetSum _ (fun j _=>I _ j),integral_const_mul,omegaModeGram]

theorem omega_gram_hermitian(a b:ℝ)(q:ℝ→Vec4)(ρ:ℝ→ℝ)(i j:Fin 5):
    conj (omegaModeGram a b q ρ i j)=omegaModeGram a b q ρ j i:=by
  unfold omegaModeGram
  rw [←integral_conj]
  apply integral_congr_ae
  filter_upwards with t
  rw [map_mul,Complex.conj_ofReal,omega_inner_symm]

#print axioms omega_gram_form_actual
#print axioms omega_gram_hermitian
end AdS5CFT4.Perturbative.QSC.MixedQ
