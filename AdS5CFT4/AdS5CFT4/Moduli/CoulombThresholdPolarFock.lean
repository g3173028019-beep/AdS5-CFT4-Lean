import AdS5CFT4.Moduli.CoulombThresholdPolarTrace
/-! Actual flavor polynomial of the selected neutral source and its
one-particle/one-antiparticle Gaussian pair matrix elements.
Five physical polarizations are summed, not six unphysical scalars. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open StaticForce MultiPhoton Real Complex Finset
open scoped BigOperators ComplexConjugate
def flavorPolynomial(b:FullScalarFrame)(u:RealSix)(W:Fin 5→ℂ):ℂ:=
 ∑i:Fin 5,∑j:Fin 5,(coefficient b u i:ℂ)*(coefficient b u j:ℂ)*W i*conj (W j)
theorem actual_flavor_polynomial(b:FullScalarFrame)(u:RealSix)(W:Fin 5→ℂ):
 ((‖∑i:Fin 5,(coefficient b u i:ℂ)*W i‖^2:ℝ):ℂ)=flavorPolynomial b u W:=by
 rw [Complex.ofReal_pow,←Complex.mul_conj']
 unfold flavorPolynomial
 rw [map_sum,sum_mul]
 simp only [map_mul,Complex.conj_ofReal,mul_sum]
 apply sum_congr rfl;intro i _
 apply sum_congr rfl;intro j _
 ring
def flavorAmplitude(b:FullScalarFrame)(u:RealSix)(i j:Fin 5):ℂ:=
 (coefficient b u i:ℂ)*(coefficient b u j:ℂ)*normalPair pairVacuum (1,1)
lemma actual_flavor_coefficient(b:FullScalarFrame)(u:RealSix)(i j:Fin 5):
 flavorAmplitude b u i j=(coefficient b u i:ℂ)*(coefficient b u j:ℂ):=by
 rw [flavorAmplitude,actual_pair_amplitude,mul_one]
theorem actual_flavor_inclusive{d:RealSix}(hd:d≠0){b:FullScalarFrame}(A:adapted d b)(u:RealSix):
 (∑i:Fin 5,∑j:Fin 5,Complex.normSq (flavorAmplitude b u i j))=transverseWeight d u:=by
 simp only [actual_flavor_coefficient,Complex.normSq_mul,Complex.normSq_ofReal,←pow_two,←mul_sum,←sum_mul]
 rw [actual_frame_parseval hd A]
 rfl
def rootPolarAmplitude{N:ℕ}(B:RootPair N→FullScalarFrame)(u:RealSix)(a b:RootPair N)
 (i j:Fin 5):ℂ:=
 ∑r:RootPair N,if a=r∧b=r then flavorAmplitude (B r) u i j else 0
theorem actual_polar_color{N:ℕ}(B:RootPair N→FullScalarFrame)(u:RealSix)(a b:RootPair N)(i j:Fin 5):
 rootPolarAmplitude B u a b i j=if a=b then flavorAmplitude (B a) u i j else 0:=by
 unfold rootPolarAmplitude
 by_cases E:a=b
 · subst b
   rw [sum_eq_single a]
   · simp
   · intro r _ h;simp [h,Ne.symm h]
   · intro H;exact (H (mem_univ a)).elim
 · rw [if_neg E]
   apply sum_eq_zero;intro r _
   simp [show ¬(a=r∧b=r) from fun H=>E (H.1.trans H.2.symm)]
#print axioms actual_flavor_polynomial
#print axioms actual_flavor_inclusive
#print axioms actual_polar_color
end AdS5CFT4.Moduli.CoulombThreshold
