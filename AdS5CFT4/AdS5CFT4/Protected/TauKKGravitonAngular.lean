import AdS5CFT4.Protected.TauKKGravitonMetric
import AdS5CFT4.Protected.TauG3AngularCharge
/-! Highest-weight angular sewing of two independent charged
scalar KK modes and a real TT mode at q=k+l. This is the actual
compact sphere integral, including the same-polarization term
which vanishes by null harmonic selection, not an assumed charge
conservation delta. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.TauGraviton
open Complex Real MeasureTheory Finset Matrix
open AdS5CFT4.Gauge.GravitonCubic
open InternalTwo
open AdS5CFT4.Protected.KK.ThreeForm.TauCubic (same_harmonic_zero opposite_harmonic)
open scoped Classical ComplexConjugate

def realWave(q:ℕ)(a:ℂ)(s:RoundFive.S):ℝ:=2*(a*conj (selectedGlobal q s)).re

lemma scalar_angular_product{k l:ℕ}(s:RoundFive.S):
 selectedGlobal k s*selectedGlobal l s=selectedGlobal (k+l) s:=by unfold selectedGlobal;rw [pow_add]

lemma selected_complex_integrable(n:ℕ):Integrable (fun s:RoundFive.S=>selectedGlobal n s) RoundFive.angular:=by
 letI:CompactSpace RoundFive.S:=isCompact_iff_compactSpace.mp (isCompact_sphere (0:RoundFive.T) 1)
 have C:Continuous (fun s:RoundFive.S=>selectedGlobal n s):=by
  unfold selectedGlobal RoundFive.harmonic RoundFive.scalar RoundFive.real6
  fun_prop
 exact C.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma square_integrable(n:ℕ):Integrable (fun s:RoundFive.S=>selectedGlobal n s*selectedGlobal n s) RoundFive.angular:=by
 simp_rw [scalar_angular_product]
 exact selected_complex_integrable (n+n)

lemma wave_product_identity(a b y:ℂ):
 2*(a*conj y).re*(b*y).re=(a*b).re*normSq y+(conj a*b*(y*y)).re:=by
 simp [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
 ring

theorem actual_real_wave_angle(n:ℕ)(a b:ℂ):
 (∫s:RoundFive.S,realWave (n+1) a s*(b*selectedGlobal (n+1) s).re ∂RoundFive.angular)=
 (a*b).re*externalAngularNorm (n+1):=by
 unfold realWave
 simp_rw [wave_product_identity]
 have K:=((square_integrable (n+1)).const_mul (conj a*b))
 have J:Integrable (fun s:RoundFive.S=>(conj a*b*(selectedGlobal (n+1) s*selectedGlobal (n+1) s)).re) RoundFive.angular:=
  Complex.reCLM.integrable_comp K
 rw [integral_add ((selected_integrable (n+1)).const_mul _) J,integral_const_mul]
 have E:=Complex.reCLM.integral_comp_comm K
 change (∫s:RoundFive.S,(conj a*b*(selectedGlobal (n+1) s*selectedGlobal (n+1) s)).re ∂RoundFive.angular)=
  (∫s:RoundFive.S,conj a*b*(selectedGlobal (n+1) s*selectedGlobal (n+1) s) ∂RoundFive.angular).re at E
 rw [E,integral_const_mul,same_harmonic_zero,mul_zero,Complex.zero_re,add_zero]
 rfl

def angularTensor(k l:ℕ)(a:ℂ)(H:M)(v w:I→ℂ)(s:RoundFive.S):ℝ:=
 pairR (realWave (k+l) a s•H) (fun i=>selectedGlobal k s*v i)
   (fun i=>conj (selectedGlobal l s)*w i)

theorem actual_three_angle(k l:ℕ)(hq:0<k+l)(a:ℂ)(H:M)(v w:I→ℂ):
 (∫s:RoundFive.S,angularTensor k l a H v w s ∂RoundFive.angular)=
 (a*pairC H v w).re*externalAngularNorm (k+l):=by
 unfold angularTensor pairR
 simp_rw [pairC_scaled,Complex.conj_conj,mul_assoc,Complex.re_ofReal_mul]
 have Q(s:RoundFive.S):selectedGlobal k s*(selectedGlobal l s*pairC H v w)=
   pairC H v w*selectedGlobal (k+l) s:=by rw [←mul_assoc,scalar_angular_product];ring
 simp_rw [Q]
 obtain ⟨n,E⟩:=Nat.exists_eq_succ_of_ne_zero hq.ne'
 rw [E]
 exact actual_real_wave_angle n a (pairC H v w)

#print axioms actual_real_wave_angle
#print axioms actual_three_angle
end AdS5CFT4.Protected.KK.ThreeForm.TauGraviton
