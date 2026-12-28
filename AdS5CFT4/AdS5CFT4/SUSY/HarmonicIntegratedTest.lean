import AdS5CFT4.SUSY.HarmonicIntegratedWeight
/-! Scalar tests of the real angular integral. An arbitrary
algebraic linear functional on the actual Fock space sees a
finite sum of continuous trigonometric scalar coefficients.
Integration is therefore rigorous without giving the whole
algebraic Fock space an arbitrary topology. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open Finset MeasureTheory
open scoped Interval Classical BigOperators
open AdS5CFT4.Perturbative.HarmonicCut

def integratedWord (xs:List Leg) : PairFock :=
  (harmonic (xs.length/2):ℂ) • wordVal xs+
    ∑ y∈otherChoices xs,(angularCoeff (leftMoves xs y) (rightMoves xs y) (stay xs y):ℂ) • target xs y

lemma actual_diag_integral (n:ℕ) : (∫θ:ℝ in (0:ℝ)..Real.pi/2,regularDiag n θ)=harmonic n :=
  diagonal_eval n

lemma actual_off_integral (xs:List Leg) (y:Sites) (hy:y∈otherChoices xs)
    (P:AdS5CFT4.Perturbative.HarmonicCut.physical xs)
    (Q:AdS5CFT4.Perturbative.HarmonicCut.physical (reassign xs y)) :
    (∫θ:ℝ in (0:ℝ)..Real.pi/2,regularOff xs y θ)=
      -angularCoeff (leftMoves xs y) (rightMoves xs y) (stay xs y) := by
  obtain ⟨p,q,hp,hq⟩:=other_moves_even xs y hy P Q
  have H:leftMoves xs y≤2*(p+1) := by unfold moves at hp;omega
  have R:rightMoves xs y=2*(p+1)-leftMoves xs y := by unfold moves at hp;omega
  have E (θ:ℝ) : regularOff xs y θ=
      ((-1:ℝ)^leftMoves xs y)*(2*Real.sin θ^(2*p+1)*Real.cos θ^(2*q+1)) := by
    rw [regularOff,hp,hq,show 2*(p+1)-1=2*p+1 by omega]
    ring
  calc
    _=∫θ:ℝ in (0:ℝ)..Real.pi/2,((-1:ℝ)^leftMoves xs y)*(2*Real.sin θ^(2*p+1)*Real.cos θ^(2*q+1)) :=
      intervalIntegral.integral_congr (fun θ _=>E θ)
    _=((-1:ℝ)^leftMoves xs y)*moved p q := by rw [intervalIntegral.integral_const_mul];rfl
    _=_:=by rw [moved_coefficient,R,hq,coefficient_nontrivial p q _ H];ring

lemma regular_test_read (ℓ:PairFock→ₗ[ℂ]ℂ) (xs:List Leg) (θ:ℝ) :
    ℓ (regularWord xs θ)=(regularDiag (xs.length/2) θ:ℂ)*ℓ (wordVal xs)-
      ∑ y∈otherChoices xs,(regularOff xs y θ:ℂ)*ℓ (target xs y) := by
  simp [regularWord,smul_eq_mul]

lemma regular_test_continuous (ℓ:PairFock→ₗ[ℂ]ℂ) (xs:List Leg) :
    Continuous (fun θ:ℝ=>ℓ (regularWord xs θ)) := by
  simp_rw [regular_test_read]
  apply Continuous.sub (Continuous.mul (Complex.continuous_ofReal.comp (regularDiag_continuous _)) continuous_const)
  exact continuous_finsetSum _ (fun y _=>Continuous.mul (Complex.continuous_ofReal.comp (regularOff_continuous _ _)) continuous_const)

lemma regular_test_integrable (ℓ:PairFock→ₗ[ℂ]ℂ) (xs:List Leg) :
    IntervalIntegrable (fun θ:ℝ=>ℓ (regularWord xs θ)) volume 0 (Real.pi/2) :=
  (regular_test_continuous ℓ xs).intervalIntegrable _ _

theorem integrated_word_test (ℓ:PairFock→ₗ[ℂ]ℂ) (xs:List Leg)
    (P:AdS5CFT4.Perturbative.HarmonicCut.physical xs) :
    (∫θ:ℝ in (0:ℝ)..Real.pi/2, ℓ (measureW θ • angular θ (wordVal xs)))=ℓ (integratedWord xs) := by
  simp_rw [actual_regular_angular xs P,regular_test_read]
  rw [intervalIntegral.integral_sub]
  swap
  · exact ((Complex.continuous_ofReal.comp (regularDiag_continuous _)).mul continuous_const).intervalIntegrable _ _
  swap
  · exact (continuous_finsetSum _ fun y _=>(Complex.continuous_ofReal.comp (regularOff_continuous _ _)).mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal,actual_diag_integral,intervalIntegral.integral_finsetSum]
  swap
  · intro y _
    exact ((Complex.continuous_ofReal.comp (regularOff_continuous _ _)).mul continuous_const).intervalIntegrable _ _
  simp only [integratedWord,map_add,map_sum,map_smul,smul_eq_mul]
  rw [sub_eq_add_neg]
  congr 1
  rw [←Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro y hy
  by_cases Q:AdS5CFT4.Perturbative.HarmonicCut.physical (reassign xs y)
  · rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal,actual_off_integral xs y hy P Q]
    push_cast
    ring
  · simp [target,Q]

#print axioms integrated_word_test
end AdS5CFT4.SUSY.HarmonicPair
