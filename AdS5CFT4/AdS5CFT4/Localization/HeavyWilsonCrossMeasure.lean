import AdS5CFT4.Localization.ChiralArbitraryNorm
/-! Two genuine arbitrary occupied Schur pole waves and a circular
Wilson insertion in the original U(N) Gaussian Weyl measure.
Both pole insertions are historical curvature-subtracted polynomial
waves (localWave), not a fictitious independent matrix ensemble.
We use the actual double Slater contraction, including coincident
eigenvalues, before proving the Slater–Condon selection. -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix
namespace AdS5CFT4.Localization.HeavyWilsonCross
open ChiralArbitrary ChiralSlater ChiralFermiEdge ChiralFermiNorm ChiralExcitedGram WilsonMultiplicative

def cross{N:ℕ}(a b:Fin N→ℕ)(t:ℝ):ℝ:=
  (∫x:cartan N,localWave a x*localWave b x*(∑i:Fin N,exp (t*x i)) ∂weylMeasure N)/partition N
def markedGram{N:ℕ}(a b:Fin N→ℕ)(k:Fin N)(t:ℝ):Matrix (Fin N) (Fin N) ℝ:=
  G (wave a) (marked (wave b) k (fun z↦exp (t*z)))
theorem cross_density{N:ℕ}(a b:Fin N→ℕ)(x:cartan N):
    weylWeight x*(localWave a x*localWave b x)=S (wave a) x*S (wave b) x:=by
  rw [←mul_assoc,ChiralArbitrary.density]
  by_cases H:S (ground N) x=0
  · simp [H,collision x H (wave b)]
  unfold localWave
  field_simp

theorem markedGram_integrable{N:ℕ}(a b:Fin N→ℕ)(k i l:Fin N)(t:ℝ):
    Integrable (fun z↦wave a i z*marked (wave b) k (fun z↦exp (t*z)) l z) stdGaussian:=by
  by_cases H:l=k
  · simpa [wave,marked,H,hfun,mul_comm,mul_left_comm,mul_assoc] using integrable_gaussianPoly (hermiteR (a i)*hermiteR (b l)) t
  · simpa [wave,marked,H] using orbit_int (a i) (b l)
theorem unmarked{N:ℕ}(a b:Fin N→ℕ)(k i l:Fin N)(H:l≠k)(t:ℝ):
    markedGram a b k t i l=if a i=b l then ((a i).factorial:ℝ) else 0:=by
  simpa [markedGram,G,wave,marked,H] using hermite_G a b i l
theorem marked_entry{N:ℕ}(a b:Fin N→ℕ)(k i:Fin N)(t:ℝ):
    markedGram a b k t i k=hermiteGram (a i) (b k) t:=by
  unfold markedGram G wave marked hermiteGram gaussianPoly hfun
  simp [Polynomial.eval_mul,mul_assoc,mul_comm,mul_left_comm]
theorem weighted_read{N:ℕ}(a b:Fin N→ℕ)(t:ℝ)(x:cartan N):
    weylWeight x*(localWave a x*localWave b x*(∑i:Fin N,exp (t*x i)))=
      ∑k,S (wave a) x*S (marked (wave b) k (fun z↦exp (t*z))) x:=by
  rw [←mul_assoc,cross_density,←mul_sum,←one_body]
  ring
theorem cross_integrable{N:ℕ}(a b:Fin N→ℕ)(t:ℝ):
    Integrable (fun x:cartan N↦localWave a x*localWave b x*(∑i:Fin N,exp (t*x i))) (weylMeasure N):=by
  have W:Measurable (weylWeight (N:=N)):=by
    simp_rw [show (weylWeight : cartan N→ℝ)=(fun x↦(∏i:Fin N,∏k∈Finset.Ioi i,(x k-x i))^2) from funext weylWeight_differences]
    fun_prop
  rw [weylMeasure,integrable_withDensity_iff_integrable_smul₀' (f:=fun x:cartan N↦ENNReal.ofReal (weylWeight x))
    (ENNReal.measurable_ofReal.comp W).aemeasurable (by simp)]
  apply (integrable_finsetSum (univ:Finset (Fin N))
    (fun k _↦int_product (wave a) (marked (wave b) k (fun z↦exp (t*z))) (fun i l↦markedGram_integrable a b k i l t))).congr
  exact Filter.Eventually.of_forall (fun x↦by
    simp only [ENNReal.toReal_ofReal (show 0≤weylWeight x from sq_nonneg _),smul_eq_mul]
    exact (weighted_read a b t x).symm)
theorem actual_cross{N:ℕ}(a b:Fin N→ℕ)(t:ℝ):
    cross a b t=(∑k:Fin N,(markedGram a b k t).det)/normProduct N:=by
  unfold cross
  rw [integral_weylMeasure]
  simp_rw [weighted_read]
  rw [integral_finsetSum _ (fun k _↦int_product (wave a) (marked (wave b) k (fun z↦exp (t*z))) (fun i l↦markedGram_integrable a b k i l t))]
  simp_rw [contract _ _ (fun _ _↦markedGram_integrable ..)]
  change (∑k:Fin N,(N.factorial:ℝ)*(markedGram a b k t).det)/partition N=_
  rw [←mul_sum,partition_exact]
  field_simp [Nat.factorial_ne_zero,(normProduct_pos N).ne']
theorem symmetric{N:ℕ}(a b:Fin N→ℕ)(t:ℝ):cross a b t=cross b a t:=by
  unfold cross
  simp_rw [mul_comm (localWave a _) (localWave b _)]
#print axioms cross_integrable
#print axioms actual_cross
end AdS5CFT4.Localization.HeavyWilsonCross
