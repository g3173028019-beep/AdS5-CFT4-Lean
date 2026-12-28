import AdS5CFT4.Protected.PlanarMonicMetric

/-! The inverse-column of the actual finite-color Gram is the
 measured Riesz particle, with its exact scale determined by the
 single-cycle probe. The fixed-charge monic norm therefore tends
 to p N^p at large rank, not merely the raw trace norm. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle.PlanarMonic
open Matrix MvPolynomial Finset Filter
open AdS5CFT4.Protected.TraceSplit (P tr)
open AdS5CFT4.Protected.SingleParticle
open AdS5CFT4.Protected.OneBridge (monicNorm actual_monic_norm_formula)
open AdS5CFT4.Perturbative.BargmannTransport (inner_conj inner_sum_right inner_sum_left inner_sub_right)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open scoped Classical Topology ComplexConjugate
local instance(p:ℕ):Fintype (Shape p):=Fintype.ofFinite _
local instance(p:ℕ):DecidableEq (Shape p):=Classical.decEq _

def dualPoly(p N:ℕ):P N:=∑s:Shape p,C (dualCoeff p N s)*traceOf N s
lemma dualPoly_mem(p N:ℕ):dualPoly p N∈GramHom N p:=by
 unfold dualPoly
 apply (GramHom N p).sum_mem
 intro s hs
 rw [←smul_eq_C_mul]
 exact (GramHom N p).smul_mem _ (traceOf_mem N s)

lemma particle_shape_pair{p N:ℕ}(hp:2≤p)(hN:p≤N)(s:Shape p):
 Gaussian.inner (traceOf N s) (particle N p)=if s=singleShape p then (p:ℂ) else 0:=by
 rw [←inner_conj]
 have H:=exact_reproduces (⟨traceOf N s,traceOf_mem N s⟩:GramHom N p)
 change Gaussian.inner (particle N p) (traceOf N s)=value N p (traceOf N s) at H
 rw [H]
 by_cases E:s=singleShape p
 · rw [if_pos E,E,traceOf_single N p (by omega),single_trace_read hN (by omega)]
   simp
 · have M:=multiSpan_le_kernel hN (traceOf_multi N hp s E)
   change valueLin N p (traceOf N s)=0 at M
   rw [valueLin_read] at M
   rw [M,if_neg E,map_zero]

lemma dualPoly_pair(p N:ℕ)(hN:0<N)(h:(gramScale p N).det≠0)(i:Shape p):
 Gaussian.inner (traceOf N i) (dualPoly p N)=(N:ℂ)^p*(if i=singleShape p then 1 else 0):=by
 rw [dualPoly,inner_sum_right]
 simp_rw [inner_scalarR]
 have K:(N:ℂ)^p≠0:=pow_ne_zero _ (by exact_mod_cast hN.ne')
 calc _=(N:ℂ)^p*(∑j:Shape p,gramScale p N i j*dualCoeff p N j):=by
           rw [mul_sum]
           apply sum_congr rfl;intro j hj
           unfold gramScale
           field_simp [K] <;>ring
      _=_:=by rw [exact_inverse_column p N h i]

theorem dualPoly_exact{p N:ℕ}(hp:2≤p)(hN:p≤N)(h:(gramScale p N).det≠0):
 dualPoly p N=C ((N:ℂ)^p/(p:ℂ))*particle N p:=by
 let F:GramHom N p:=⟨dualPoly p N-C ((N:ℂ)^p/(p:ℂ))*particle N p,
  (GramHom N p).sub_mem (dualPoly_mem p N) (by rw [←smul_eq_C_mul];exact (GramHom N p).smul_mem _ (inverseGramVector N p).property)⟩
 have E(s:Shape p):Gaussian.inner (traceOf N s) F.val=0:=by
  change Gaussian.inner (traceOf N s) (dualPoly p N-C ((N:ℂ)^p/(p:ℂ))*particle N p)=0
  rw [AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,dualPoly_pair p N (by omega) h s,inner_scalarR,particle_shape_pair hp hN s]
  by_cases hs:s=singleShape p
  · rw [if_pos hs,if_pos hs,mul_one,div_mul_cancel₀ _ (by exact_mod_cast (show p≠0 by omega)),sub_self]
  · rw [if_neg hs,if_neg hs,mul_zero,mul_zero,sub_self]
 exact sub_eq_zero.mp (all_shapes_separate N p F E)

lemma dualPoly_particle_pair{p N:ℕ}(hp:2≤p)(hN:p≤N):
 Gaussian.inner (dualPoly p N) (particle N p)=conj (dualCoeff p N (singleShape p))*(p:ℂ):=by
 rw [dualPoly,inner_sum_left]
 simp_rw [inner_scalarL,particle_shape_pair hp hN]
 rw [sum_eq_single (singleShape p)]
 · simp
 · intro s hs hn;rw [if_neg hn,mul_zero]
 · simp

lemma normalized_monic_inverse{p N:ℕ}(hp:2≤p)(hN:p≤N)(h:(gramScale p N).det≠0):
 monicNorm N p/(N:ℝ)^p=((dualCoeff p N (singleShape p)).re)⁻¹:=by
 have E:=dualPoly_particle_pair hp hN
 rw [dualPoly_exact hp hN h,inner_scalarL] at E
 change conj ((N:ℂ)^p/(p:ℂ))*particleNorm N p=conj (dualCoeff p N (singleShape p))*(p:ℂ) at E
 have R:conj ((N:ℂ)^p/(p:ℂ))=(((N:ℝ)^p/(p:ℝ):ℝ):ℂ):=by
  rw [map_div₀,map_pow,map_natCast,map_natCast]
  push_cast;rfl
 rw [R] at E
 have H:=congrArg Complex.re E
 have E2:(N:ℝ)^p/(p:ℝ)*(particleNorm N p).re=(dualCoeff p N (singleShape p)).re*(p:ℝ):=by
  rw [Complex.re_ofReal_mul,Complex.mul_re] at H
  simpa only [Complex.conj_re,Complex.natCast_re,Complex.natCast_im,mul_zero,sub_zero] using H
 have hn:(N:ℝ)^p≠0:=pow_ne_zero _ (by exact_mod_cast (show N≠0 by omega))
 have hq:(p:ℝ)≠0:=by exact_mod_cast (show p≠0 by omega)
 have hpos := norm_pos hN (show 0<p by omega)
 have E3:(dualCoeff p N (singleShape p)).re=(N:ℝ)^p/(p:ℝ)^2*(particleNorm N p).re:=by
  field_simp [hq] at E2 ⊢
  linarith
 rw [actual_monic_norm_formula (by omega) hN,E3]
 field_simp [hn,hq,hpos.ne'] <;>ring

theorem actual_fixed_charge_monic_limit(p:ℕ)(hp:2≤p):
 Tendsto (fun N:ℕ=>monicNorm N p/(N:ℝ)^p) atTop (𝓝 (p:ℝ)):=by
 have E:=Complex.continuous_re.continuousAt.tendsto.comp (actual_dual_coefficient_limit p hp)
 have H:((p:ℂ)⁻¹).re=(p:ℝ)⁻¹:=by rw [←Complex.ofReal_natCast,←Complex.ofReal_inv,Complex.ofReal_re]
 rw [H] at E
 have U:=E.inv₀ (inv_ne_zero (by exact_mod_cast (show p≠0 by omega)))
 rw [inv_inv] at U
 apply U.congr'
 filter_upwards [eventual_gram_invertible p,eventually_ge_atTop p] with N hdet hN
 exact (normalized_monic_inverse hp hN hdet).symm

#print axioms dualPoly_exact
#print axioms normalized_monic_inverse
#print axioms actual_fixed_charge_monic_limit
end AdS5CFT4.Protected.SingleParticle.PlanarMonic
