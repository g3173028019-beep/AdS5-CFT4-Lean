import AdS5CFT4.Localization.RankJumpShiftedMeasure
import AdS5CFT4.Localization.RankJumpMoment
/-! The original complex finite-color localization integral with
the shifted Nahm roots is genuinely equivalent, after its global
phase, to a positive real Weyl measure. The odd sinh zero is a
null set for nonzero physical Gaussian width. North and south
insertions under the COMMON supplied polynomial prescription
differ by the actual finite imaginary Nahm string, not a guessed
asymptotic correction. -/
noncomputable section
open Complex Finset MeasureTheory ProbabilityTheory MvPolynomial
open scoped ENNReal
namespace AdS5CFT4.Localization.RankJumpShifted
variable {N:ℕ}

def phase(odd:Bool)(m:ℕ):ℂ:=(-1:ℂ)^m*(if odd then -Complex.I else 1)
def flux(odd:Bool)(m:ℕ):ℕ:=2*m+(if odd then 1 else 0)
def originalMatrix(odd:Bool)(m:ℕ)(s:ℝ)(x:cartan N):ℂ:=
    ∏i:Fin N,original (flux odd m) (s*x i)

theorem phase_ne(odd:Bool)(m:ℕ):phase odd m≠0:=by
  cases odd <;>simp [phase,Complex.I_ne_zero]

theorem one_phase(odd:Bool)(m:ℕ)(a:ℝ)(H:a≠0):
    original (flux odd m) a=phase odd m*(oneWeight odd m a:ℂ):=by
  cases odd
  · simpa [flux,phase,oneWeight] using original_even m a
  · simpa [flux,phase,oneWeight] using original_odd m a H

theorem actual_matrix_phase(odd:Bool)(m:ℕ)(s:ℝ)(x:cartan N)
    (H:∀i:Fin N,s*x i≠0):
    originalMatrix odd m s x=(phase odd m)^N*(matrixWeight odd m s x:ℂ):=by
  unfold originalMatrix matrixWeight
  simp_rw [one_phase odd m _ (H _)]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,Complex.ofReal_prod]

theorem coordinate_regular(N:ℕ)(i:Fin N):∀ᵐx:cartan N ∂weylMeasure N,x i≠0:=by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  have E:(gaussianCartan N).map (fun x:cartan N=>x i)=stdGaussian:=
    (measurePreserving_eval (fun _:Fin N=>stdGaussian) i).map_eq
  have H:∀ᵐx:ℝ ∂stdGaussian,x≠0:=by
    apply ae_iff.2
    apply gaussianReal_absolutelyContinuous (0:ℝ) (by norm_num)
    simp
  rw [←E] at H
  exact (ae_map_iff (measurable_pi_apply i).aemeasurable (measurableSet_singleton (0:ℝ)).compl).1 H

theorem actual_phase_ae(N:ℕ)(odd:Bool)(m:ℕ)(s:ℝ)(S:s≠0):
    (originalMatrix odd m s : cartan N→ℂ)=ᵐ[weylMeasure N]
      fun x=>(phase odd m)^N*(matrixWeight odd m s x:ℂ):=by
  filter_upwards [ae_all_iff.2 (coordinate_regular N)] with x H
  exact actual_matrix_phase odd m s x (fun i=>mul_ne_zero S (H i))

def complexObserved(odd:Bool)(m:ℕ)(s:ℝ)(p:MvPolynomial (Fin N) ℝ):ℂ:=
  ∫x:cartan N,originalMatrix odd m s x*(eval x p:ℂ) ∂weylMeasure N
def realObserved(odd:Bool)(m:ℕ)(s:ℝ)(p:MvPolynomial (Fin N) ℝ):ℝ:=
  ∫x:cartan N,matrixWeight odd m s x*eval x p ∂weylMeasure N

theorem observed_phase(odd:Bool)(m:ℕ)(s:ℝ)(S:s≠0)(p:MvPolynomial (Fin N) ℝ):
    complexObserved odd m s p=(phase odd m)^N*(realObserved odd m s p:ℂ):=by
  unfold complexObserved realObserved
  have E:(fun x:cartan N=>originalMatrix odd m s x*(eval x p:ℂ)) =ᵐ[weylMeasure N]
      (fun x=>(phase odd m)^N*((matrixWeight odd m s x*eval x p:ℝ):ℂ)) :=
    (actual_phase_ae N odd m s S).mono (fun x H=>by
      change originalMatrix odd m s x=(phase odd m)^N*(matrixWeight odd m s x:ℂ) at H
      simp only [H,Complex.ofReal_mul]
      ring)
  rw [integral_congr_ae E,integral_const_mul,integral_complex_ofReal]

def normalized(odd:Bool)(m:ℕ)(s:ℝ)(p:MvPolynomial (Fin N) ℝ):ℝ:=
  realObserved odd m s p/positivePartition N odd m s
def normalizedComplex(odd:Bool)(m:ℕ)(s:ℝ)(p:MvPolynomial (Fin N) ℝ):ℂ:=
  complexObserved odd m s p/complexObserved odd m s (1:MvPolynomial (Fin N) ℝ)

theorem true_normalized(odd:Bool)(m:ℕ)(s:ℝ)(S:s≠0)(p:MvPolynomial (Fin N) ℝ):
    normalizedComplex odd m s p=(normalized odd m s p:ℂ):=by
  unfold normalizedComplex normalized
  rw [observed_phase _ _ _ S,observed_phase _ _ _ S]
  have E:realObserved odd m s (1:MvPolynomial (Fin N) ℝ)=positivePartition N odd m s:=by
    simp [realObserved,positivePartition]
  rw [E,Complex.ofReal_div,mul_div_mul_left _ _ (pow_ne_zero _ (phase_ne odd m))]

theorem normalized_shift(odd:Bool)(m:ℕ)(s:ℝ)(p:MvPolynomial (Fin N) ℝ)(c:ℝ):
    normalized odd m s (p+C c)=normalized odd m s p+c:=by
  unfold normalized realObserved
  simp only [map_add,eval_C,mul_add]
  have E:(∫x:cartan N,matrixWeight odd m s x*eval x p+matrixWeight odd m s x*c ∂weylMeasure N)=
      (∫x:cartan N,matrixWeight odd m s x*eval x p ∂weylMeasure N)+
      ∫x:cartan N,matrixWeight odd m s x*c ∂weylMeasure N:=
    integral_add (source_integrable odd m s p) ((weight_integrable odd m s).mul_const c)
  rw [E,integral_mul_const,←positivePartition]
  field_simp [(positive_partition N odd m s).ne']

/-- The original rank-k imaginary string contributes this finite
    constant for the selected common quadratic polynomial f(a)=a²−c. -/
def poleQuadratic(k:ℕ)(c:ℝ):ℝ:=∑i∈range k,(-(root k i)^2-c)
theorem pole_quadratic(k:ℕ)(c:ℝ):
    poleQuadratic k c= -(k:ℝ)*((k:ℝ)^2-1)/12-k*c:=by
  have E:(∑i∈range k,(root k i)^2)=(k:ℝ)*((k:ℝ)^2-1)/12:=by
    have H:=RankJumpMoment.centered k
    unfold RankJumpNahm.t at H
    rw [Fin.sum_univ_eq_sum_range (fun i:ℕ=>(((k:ℝ)-1)/2-(i:ℝ))^2)] at H
    rw [←H]
    apply sum_congr rfl;intro i _
    unfold root
    ring
  unfold poleQuadratic
  rw [sum_sub_distrib,sum_neg_distrib,E,sum_const,card_range,nsmul_eq_mul]
  ring

theorem actual_pole_difference(odd:Bool)(m:ℕ)(s:ℝ)(S:s≠0)
    (p:MvPolynomial (Fin N) ℝ)(c:ℝ):
    normalizedComplex odd m s (p+C (poleQuadratic (flux odd m) c))-
      normalizedComplex odd m s p=(poleQuadratic (flux odd m) c:ℂ):=by
  rw [true_normalized _ _ _ S,true_normalized _ _ _ S,normalized_shift,Complex.ofReal_add]
  ring

#print axioms true_normalized
#print axioms pole_quadratic
#print axioms actual_pole_difference
end AdS5CFT4.Localization.RankJumpShifted
