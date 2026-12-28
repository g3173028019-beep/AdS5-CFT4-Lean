import AdS5CFT4.Localization.ChiralFermiEdge
/-! # Actual circular Wilson / arbitrary occupied Schur wave overlap
All ordered orbitals (not only a trace raising a single sea level)
are allowed in the actual Hermite Slater polynomial. A single-body
Wilson insertion can transfer at most one occupied level; two
levels outside the original sea give an exact vanishing theorem in
the measured finite-rank Gaussian ensemble.
-/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix
namespace AdS5CFT4.Localization.ChiralArbitrary
open ChiralSlater ChiralFermiEdge ChiralExcitedGram WilsonMultiplicative

def localWave{N:ℕ}(a:Fin N→ℕ)(x:cartan N):ℝ:=S (wave a) x/S (ground N) x
def mixed{N:ℕ}(a:Fin N→ℕ)(t:ℝ):ℝ:=
  (∫x:cartan N,localWave a x*(∑i:Fin N,exp (t*x i)) ∂weylMeasure N)/partition N
def gram{N:ℕ}(a:Fin N→ℕ)(k:Fin N)(t:ℝ):Matrix (Fin N) (Fin N) ℝ:=
  G (wave a) (marked (ground N) k (fun z↦exp (t*z)))

theorem density{N:ℕ}(a:Fin N→ℕ)(x:cartan N):
    weylWeight x*localWave a x=S (wave a) x*S (ground N) x:=by
  change (vandermonde x).det^2*(S (wave a) x/S (ground N) x)=_
  rw [←vacuum]
  by_cases H:S (ground N) x=0
  · simp [H]
  field_simp

theorem gram_integrable{N:ℕ}(a:Fin N→ℕ)(k i l:Fin N)(t:ℝ):
    Integrable (fun z↦wave a i z*marked (ground N) k (fun z↦exp (t*z)) l z) stdGaussian:=by
  by_cases H:l=k
  · simpa [wave,ground,marked,H,mul_assoc,mul_comm,mul_left_comm] using orbit_integrable (a i) l t
  · simpa [wave,ground,marked,H] using orbit_int (a i) l

theorem gram_unmarked{N:ℕ}(a:Fin N→ℕ)(k i l:Fin N)(H:l≠k)(t:ℝ):
    gram a k t i l=if a i=l.val then ((a i).factorial:ℝ) else 0:=by
  simpa [gram,G,wave,ground,marked,H] using hermite_G a (Fin.val : Fin N→ℕ) i l

theorem gram_marked{N:ℕ}(a:Fin N→ℕ)(k i:Fin N)(t:ℝ):
    gram a k t i k=hermiteGram (a i) k t:=by
  unfold gram G wave marked ground hermiteGram gaussianPoly hfun
  simp [wave,hfun,Polynomial.eval_mul,mul_assoc,mul_comm,mul_left_comm]

theorem weighted_read{N:ℕ}(a:Fin N→ℕ)(t:ℝ)(x:cartan N):
    weylWeight x*(localWave a x*(∑i:Fin N,exp (t*x i)))=
      ∑ k,S (wave a) x*S (marked (ground N) k (fun z↦exp (t*z))) x:=by
  rw [←mul_assoc,density,←mul_sum,←one_body]
  ring

theorem mixed_integrable{N:ℕ}(a:Fin N→ℕ)(t:ℝ):
    Integrable (fun x:cartan N↦localWave a x*(∑i:Fin N,exp (t*x i))) (weylMeasure N):=by
  have W:Measurable (weylWeight (N:=N)):=by
    simp_rw [show (weylWeight : cartan N→ℝ)=(fun x↦(∏i:Fin N,∏k∈Finset.Ioi i,(x k-x i))^2) from funext weylWeight_differences]
    fun_prop
  rw [weylMeasure,integrable_withDensity_iff_integrable_smul₀' (f:=fun x:cartan N↦ENNReal.ofReal (weylWeight x))
    (ENNReal.measurable_ofReal.comp W).aemeasurable (by simp)]
  apply (integrable_finsetSum (univ:Finset (Fin N))
    (fun k _↦int_product (wave a) (marked (ground N) k (fun z↦exp (t*z)))
      (fun i l↦gram_integrable a k i l t))).congr
  exact Filter.Eventually.of_forall (fun x↦by
    simp only [ENNReal.toReal_ofReal (show 0≤weylWeight x from sq_nonneg _),smul_eq_mul]
    exact (weighted_read a t x).symm)

theorem actual_mixed{N:ℕ}(a:Fin N→ℕ)(t:ℝ):
    mixed a t=(∑k:Fin N,(gram a k t).det)/normProduct N:=by
  unfold mixed
  rw [integral_weylMeasure]
  simp_rw [weighted_read]
  rw [integral_finsetSum _ (fun k _↦int_product (wave a) (marked (ground N) k (fun z↦exp (t*z)))
    (fun i l↦gram_integrable a k i l t))]
  simp_rw [contract _ _ (fun _ _↦gram_integrable ..)]
  change (∑k:Fin N,(N.factorial:ℝ)*(gram a k t).det)/partition N=_
  rw [←mul_sum,partition_exact]
  field_simp [Nat.factorial_ne_zero,(normProduct_pos N).ne']

theorem high_unmarked_zero{N:ℕ}(a:Fin N→ℕ)(k i l:Fin N)(H:l≠k)(A:N≤a i)(t:ℝ):
    gram a k t i l=0:=by
  rw [gram_unmarked a k i l H t]
  have P:=l.isLt
  simp [show a i≠l.val by omega]

theorem two_high_det_zero{N:ℕ}(a:Fin N→ℕ){i j:Fin N}(NE:i≠j)
    (H:N≤a i)(J:N≤a j)(k:Fin N)(t:ℝ):(gram a k t).det=0:=by
  rw [Matrix.det_apply']
  apply sum_eq_zero
  intro p _
  by_cases K:p.symm i=k
  · have L:p.symm j≠k:=by intro e;exact NE (p.symm.injective (K.trans e.symm))
    rw [prod_eq_zero (f:=fun l↦gram a k t (p l) l) (mem_univ (p.symm j))
      (by rw [p.apply_symm_apply];exact high_unmarked_zero a k j _ L J t),mul_zero]
  · rw [prod_eq_zero (f:=fun l↦gram a k t (p l) l) (mem_univ (p.symm i))
      (by rw [p.apply_symm_apply];exact high_unmarked_zero a k i _ K H t),mul_zero]

theorem two_high_mixed_zero{N:ℕ}(a:Fin N→ℕ){i j:Fin N}(NE:i≠j)
    (H:N≤a i)(J:N≤a j)(t:ℝ):mixed a t=0:=by
  rw [actual_mixed,sum_eq_zero (fun k _↦two_high_det_zero a NE H J k t),zero_div]

theorem permuted_S{N:ℕ}(a:Fin N→ℕ)(p:Equiv.Perm (Fin N))(x:cartan N):
    S (wave (a ∘ p)) x=eps p*S (wave a) x:=by
  unfold S
  change ((Matrix.of (fun i j:Fin N↦wave a j (x i))).submatrix id p).det=_
  rw [Matrix.det_permute']

theorem permuted_wave{N:ℕ}(a:Fin N→ℕ)(p:Equiv.Perm (Fin N))(x:cartan N):
    localWave (a ∘ p) x=eps p*localWave a x:=by
  unfold localWave
  rw [permuted_S]
  ring

theorem permuted_mixed{N:ℕ}(a:Fin N→ℕ)(p:Equiv.Perm (Fin N))(t:ℝ):
    mixed (a ∘ p) t=eps p*mixed a t:=by
  unfold mixed
  simp_rw [permuted_wave,mul_assoc,integral_const_mul]
  ring

theorem actual_single_hook{N:ℕ}(p:Equiv.Perm (Fin N))(j:Fin N)(J:ℕ)(H:N≤j.val+J)(t:ℝ):
    mixed (level j J ∘ p) t=eps p*exp (t^2/2)*t^J*assoc j J (t^2):=by
  rw [permuted_mixed,show mixed (level j J) t=transfer j J t from measured_hole j H t,exact_gram]
  ring
#print axioms mixed_integrable
#print axioms actual_mixed
#print axioms two_high_mixed_zero
#print axioms actual_single_hook
end AdS5CFT4.Localization.ChiralArbitrary
