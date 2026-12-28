import AdS5CFT4.Protected.ChargeThreeHookSelectedNorm
import AdS5CFT4.Protected.MixedKKSpinTwoAngular

/-! Independent selected scalar harmonic of KK spin-two k=2.
For conjugate-plane null waves ep,em, their true degree-two
pair harmonic is ℓ_ep ℓ_em−r²/6. Its absolute sphere norm and
true 33 angular cubic follow from the *original* q=|z₁|² sphere
moments. This is the angular part of a massive spin-two field,
distinct from the BF scalar with the same harmonic degree. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange.ThreeHook
open KK.Polarization RoundFive MvPolynomial Finset MeasureTheory
open RoundFive.GeneralMoment
open scoped Classical ComplexConjugate

def tensorH2:P:=product ep em-C (1/6:ℂ)*radiusSq
lemma actual_harmonic_H2:lap tensorH2=0:=by
 unfold tensorH2
 rw [map_sub,lp,tests.2.2.1,C_mul',map_smul,lap_radius]
 simp only [Algebra.smul_def,algebraMap_eq]
 rw [show (12:P)=C (12:ℂ) from (map_ofNat C 12).symm,←map_mul,show (1/6:ℂ)*12=2 by norm_num]
 norm_num
lemma actual_H2_hom:tensorH2.IsHomogeneous 2:=by unfold tensorH2;exact (product_hom _ _).sub (radiusSq_hom.C_mul _)
lemma H2_read(s:S):eval (real6 s) tensorH2=((diskQ s/2-1/6:ℝ):ℂ):=by
 unfold tensorH2
 rw [map_sub,map_mul,eval_C,q_read,S5Spectral.true_radius_eval]
 push_cast
 ring

def tensorNormH2:ℂ:=∫s:S,conj (eval (real6 s) tensorH2)*eval (real6 s) tensorH2 ∂angular
lemma norm_integrand(s:S):conj (eval (real6 s) tensorH2)*eval (real6 s) tensorH2=
 ((diskQ s^2/4-diskQ s/6+1/36:ℝ):ℂ):=by
 rw [H2_read,Complex.conj_ofReal]
 push_cast
 ring

theorem measured_H2_norm:tensorNormH2=(Real.pi:ℂ)^3/72:=by
 unfold tensorNormH2
 simp_rw [norm_integrand]
 rw [integral_complex_ofReal]
 let A:=fun s:S=>diskQ s^2/4
 let B:=fun s:S=>diskQ s/6
 let C':=fun s:S=>diskQ s^0/36
 have HA:Integrable A angular:=(disk_integrable 2).div_const 4
 have HB:Integrable B angular:=by simpa only [pow_one] using (disk_integrable 1).div_const 6
 have HC:Integrable C' angular:=(disk_integrable 0).div_const 36
 change Complex.ofReal (∫s:S,(A-B) s+1/36 ∂angular)=_
 rw [show (∫s:S,(A-B) s+1/36 ∂angular)=(∫s:S,(A-B) s+C' s ∂angular) by simp [C'],integral_add (HA.sub HB) HC]
 change Complex.ofReal ((∫s:S,A s-B s ∂angular)+(∫s:S,C' s ∂angular))=_
 rw [integral_sub HA HB]
 unfold A B C'
 rw [integral_div,integral_div,integral_div,←show (∫s:S,diskQ s^1 ∂angular)=∫s:S,diskQ s ∂angular by simp,disk_moment,disk_moment,disk_moment]
 norm_num
 push_cast
 ring

def tensorCubicH2:ℂ:=∫s:S,harmonic ep s^3*harmonic em s^3*eval (real6 s) tensorH2 ∂angular
lemma cubic_integrand(s:S):harmonic ep s^3*harmonic em s^3*eval (real6 s) tensorH2=
 ((diskQ s^4/16-diskQ s^3/48:ℝ):ℂ):=by
 have Q:harmonic ep s*harmonic em s=(diskQ s/2:ℝ):=by
  have E:=q_read s
  unfold product at E;simp_rw [map_mul,read_lin] at E;exact E
 rw [←mul_pow,Q,H2_read]
 push_cast
 ring
theorem measured_H2_cubic:tensorCubicH2=(Real.pi:ℂ)^3/480:=by
 unfold tensorCubicH2;simp_rw [cubic_integrand]
 rw [integral_complex_ofReal,integral_sub ((disk_integrable 4).div_const 16) ((disk_integrable 3).div_const 48),integral_div,integral_div,disk_moment,disk_moment]
 norm_num
 push_cast
 ring

#print axioms actual_harmonic_H2
#print axioms measured_H2_norm
#print axioms measured_H2_cubic
end AdS5CFT4.Protected.MixedExchange.ThreeHook
