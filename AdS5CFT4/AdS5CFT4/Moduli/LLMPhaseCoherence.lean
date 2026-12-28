import AdS5CFT4.Moduli.LLMPhaseOrbitalGram
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Probe
open Real MeasureTheory Complex
open AdS4CFT3.D4FluxActualBargmannProbabilityMeasure (μ)
open scoped ComplexConjugate

def mixedWave(k l:ℕ)(σ:ℝ)(z:ℂ):ℂ:=(unitOrbital k z+(σ:ℂ)*unitOrbital l z)/normScale 2
lemma actual_mixed_pair(k l:ℕ)(σ τ:ℝ)(z:ℂ):
 conj (mixedWave k l σ z)*mixedWave k l τ z=
 (unitPair k k z+(τ:ℂ)*unitPair k l z+(σ:ℂ)*unitPair l k z+((σ:ℂ)*(τ:ℂ))*unitPair l l z)/2:=by
 have C:conj (normScale 2)=normScale 2:=by simp [normScale]
 have D:(normScale 2)^2=2:=by simpa using normScale_sq 2
 unfold mixedWave
 simp [map_div,map_add,map_mul,Complex.conj_ofReal,C]
 rw [div_mul_div_comm,←pow_two,D]
 simp_rw [←actual_unit_pair]
 ring

def mixRead(k l:ℕ)(σ τ:ℝ)(f:ℂ→ℂ):ℂ:=∫z:ℂ,f z*(conj (mixedWave k l σ z)*mixedWave k l τ z) ∂μ
theorem actual_mixed_read(k l:ℕ)(σ τ:ℝ)(f:ℂ→ℂ)
 (I:Integrable (fun z=>f z*unitPair k k z) μ)(J:Integrable (fun z=>f z*unitPair k l z) μ)
 (K:Integrable (fun z=>f z*unitPair l k z) μ)(L:Integrable (fun z=>f z*unitPair l l z) μ):
 mixRead k l σ τ f=(pairRead f k k+(τ:ℂ)*pairRead f k l+(σ:ℂ)*pairRead f l k+((σ:ℂ)*(τ:ℂ))*pairRead f l l)/2:=by
 have E(z:ℂ):f z*(conj (mixedWave k l σ z)*mixedWave k l τ z)=
  (f z*unitPair k k z+(τ:ℂ)*(f z*unitPair k l z)+(σ:ℂ)*(f z*unitPair l k z)+((σ:ℂ)*(τ:ℂ))*(f z*unitPair l l z))/2:=by rw [actual_mixed_pair];ring
 unfold mixRead pairRead
 simp_rw [E]
 rw [integral_div]
 change ((∫z:ℂ, (((fun z=>f z*unitPair k k z)+(fun z=>(τ:ℂ)*(f z*unitPair k l z)))+(fun z=>(σ:ℂ)*(f z*unitPair l k z))+(fun z=>((σ:ℂ)*(τ:ℂ))*(f z*unitPair l l z))) z ∂μ)/2)=_
 rw [integral_add' ((I.add (J.const_mul (τ:ℂ))).add (K.const_mul (σ:ℂ))) (L.const_mul ((σ:ℂ)*(τ:ℂ))),
  integral_add' (I.add (J.const_mul (τ:ℂ))) (K.const_mul (σ:ℂ)),integral_add' I (J.const_mul (τ:ℂ)),integral_const_mul,integral_const_mul,integral_const_mul]
lemma actual_constant_pair_read(i j:ℕ):pairRead (fun _=>1) i j=if i=j then 1 else 0:=by
 unfold pairRead
 simp only [one_mul]
 exact actual_unit_overlap i j
theorem actual_mix_constant {k l:ℕ}(ne:k≠l)(σ τ:ℝ):mixRead k l σ τ (fun _=>1)=(1+(σ:ℂ)*(τ:ℂ))/2:=by
 have I(i j:ℕ):Integrable (fun z=> (1:ℂ)*unitPair i j z) μ:=by simpa using unit_pair_integrable i j
 rw [actual_mixed_read k l σ τ _ (I k k) (I k l) (I l k) (I l l)]
 simp [actual_constant_pair_read,ne,Ne.symm ne]
theorem actual_phase_orthonormal {k l:ℕ}(ne:k≠l):mixRead k l 1 1 (fun _=>1)=1 ∧ mixRead k l (-1) (-1) (fun _=>1)=1 ∧ mixRead k l 1 (-1) (fun _=>1)=0:=by
 rw [actual_mix_constant ne,actual_mix_constant ne,actual_mix_constant ne];norm_num
theorem actual_radial_phase_blind{k l:ℕ}(ne:k≠l)(f:ℝ→ℂ)
 (I:Integrable (fun z=>radialTest f z*unitPair k k z) μ)(J:Integrable (fun z=>radialTest f z*unitPair k l z) μ)
 (K:Integrable (fun z=>radialTest f z*unitPair l k z) μ)(L:Integrable (fun z=>radialTest f z*unitPair l l z) μ):
 mixRead k l 1 1 (radialTest f)=mixRead k l (-1) (-1) (radialTest f):=by
 rw [actual_mixed_read k l 1 1 _ I J K L,actual_mixed_read k l (-1) (-1) _ I J K L,
  actual_radial_cross ne f,actual_radial_cross ne.symm f]
 norm_num <;>ring
theorem actual_angular_phase_read(k m:ℕ)(hm:0<m)(σ:ℝ):
 mixRead k (k+m) σ σ (fun z=>z^m)=(σ:ℂ)*(k+m).factorial/(2*(normScale (k+m)*normScale k)):=by
 rw [actual_mixed_read k (k+m) σ σ _ (hol_pair_integrable k k m) (hol_pair_integrable k (k+m) m) (hol_pair_integrable (k+m) k m) (hol_pair_integrable (k+m) (k+m) m)]
 have E0:k≠k+m:=by omega
 have E1:k≠k+m+m:=by omega
 have E2:k+m≠k+m+m:=by omega
 simp [actual_holomorphic_read,E0,E1,E2,hm.ne'] <;>ring
theorem actual_phase_detected(k m:ℕ)(hm:0<m):mixRead k (k+m) 1 1 (fun z=>z^m)≠mixRead k (k+m) (-1) (-1) (fun z=>z^m):=by
 intro e
 rw [actual_angular_phase_read k m hm,actual_angular_phase_read k m hm] at e
 have Z:((k+m).factorial:ℂ)/(2*(normScale (k+m)*normScale k))=0:=by push_cast at e;linear_combination e/2
 exact (div_ne_zero (by exact_mod_cast Nat.factorial_ne_zero (k+m)) (mul_ne_zero (by norm_num) (mul_ne_zero (normScale_ne _) (normScale_ne _)))) Z
#print axioms actual_phase_orthonormal
#print axioms actual_radial_phase_blind
#print axioms actual_phase_detected
end AdS5CFT4.Moduli.LLM.Probe
