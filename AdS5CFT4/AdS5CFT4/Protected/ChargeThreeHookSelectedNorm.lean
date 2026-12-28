import AdS5CFT4.Protected.ChargeThreeHookMeasuredVertex
import AdS5CFT4.Protected.ShapeTensorNorm
import AdS5CFT4.Protected.MixedKKCanonicalVector
import AdS5CFT4.Protected.S5SpectralFischerDecomposition

/-! Independent selected massive-vector angular norm. Use the same
two complex-null polarizations ep,em with ep·em=1 and distinct
Hermitian norms. Their true hook W3 on the real sphere has squared
density q(q/2−1/4)², q=|z₁|². Ordinary compact sphere moments of
q,q²,q³ evaluate its norm before any 5d AF canonical coefficient. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange.ThreeHook
open KK.Polarization RoundFive MvPolynomial Finset HookProjection MeasureTheory
open RoundFive.GeneralMoment
open scoped Classical ComplexConjugate

def diskQ(s:S):ℝ:=Complex.normSq (s.val 0)
lemma q_read(s:S):eval (real6 s) (product ep em)=(diskQ s/2:ℝ):=by
 unfold product diskQ
 simp only [map_mul,read_lin]
 unfold scalar ep em real6
 apply Complex.ext <;>simp [Fin.sum_univ_six,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_ofNat] <;>ring
lemma selected_kill_read(s:S)(i:Axis):
 eval (real6 s) (kill1 ep em i)=if i=0 then -Complex.I*((s.val 0).im:ℂ) else if i=1 then Complex.I*((s.val 0).re:ℂ) else 0:=by
 unfold kill1
 simp only [map_sub,map_mul,eval_C,read_lin]
 unfold ep em scalar real6
 fin_cases i <;> apply Complex.ext <;>simp [Fin.sum_univ_six,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_ofNat] <;>ring

lemma selected_hook_read(s:S)(i:Axis):
 eval (real6 s) (hook3 ep em i)=((diskQ s/2-1/4:ℝ):ℂ)*(if i=0 then -Complex.I*((s.val 0).im:ℂ) else if i=1 then Complex.I*((s.val 0).re:ℂ) else 0):=by
 unfold hook3
 rw [map_mul,map_sub,map_mul,eval_C,q_read,tests.2.2.1,S5Spectral.true_radius_eval,selected_kill_read]
 push_cast
 ring

lemma hook_square_density(s:S):
 (∑i:Axis,conj (eval (real6 s) (hook3 ep em i))*eval (real6 s) (hook3 ep em i))=
 ((diskQ s*(diskQ s/2-1/4)^2:ℝ):ℂ):=by
 simp_rw [selected_hook_read]
 let A:ℝ:=diskQ s/2-1/4
 have H0:conj ((A:ℂ)*(-Complex.I*((s.val 0).im:ℂ)))*((A:ℂ)*(-Complex.I*((s.val 0).im:ℂ)))=
  ((A^2*(s.val 0).im^2:ℝ):ℂ):=by
   simp only [map_mul,map_neg,Complex.conj_ofReal,Complex.conj_I]
   push_cast;ring_nf
   simp [Complex.I_sq]
 have H1:conj ((A:ℂ)*(Complex.I*((s.val 0).re:ℂ)))*((A:ℂ)*(Complex.I*((s.val 0).re:ℂ)))=
  ((A^2*(s.val 0).re^2:ℝ):ℂ):=by
   simp only [map_mul,map_neg,Complex.conj_ofReal,Complex.conj_I]
   push_cast;ring_nf
   simp [Complex.I_sq]
 change (∑i:Axis,conj ((A:ℂ)*(if i=0 then -Complex.I*((s.val 0).im:ℂ) else if i=1 then Complex.I*((s.val 0).re:ℂ) else 0))*
 ((A:ℂ)*(if i=0 then -Complex.I*((s.val 0).im:ℂ) else if i=1 then Complex.I*((s.val 0).re:ℂ) else 0)))=_
 norm_num [Fin.sum_univ_six]
 unfold A diskQ
 simp only [Complex.normSq_apply]
 push_cast
 ring_nf
 simp only [Complex.I_sq,neg_mul,mul_neg,one_mul,mul_one]
 ring

lemma disk_integrable(n:ℕ):Integrable (fun s:S=>diskQ s^n) angular:=by
 have E:ShapeTensor.planeMoment n 0=(fun s:S=>diskQ s^n):=by funext s;simp [ShapeTensor.planeMoment,diskQ]
 rw [←E];exact ShapeTensor.actual_plane_integrable n 0
lemma disk_moment(n:ℕ):(∫s:S,diskQ s^n ∂angular)=2*Real.pi^3*(n.factorial:ℝ)/(n+2).factorial:=by
 simpa [ShapeTensor.planeMoment,diskQ] using ShapeTensor.plane_moment n 0

theorem selected_hook_norm:spherePair (hook3 ep em) (hook3 ep em)=(Real.pi:ℂ)^3/240:=by
 unfold spherePair
 have H(i:Axis):Integrable (fun s:S=>conj (eval (real6 s) (hook3 ep em i))*eval (real6 s) (hook3 ep em i)) angular:=by
  simp_rw [←evalCF_at]
  exact ((Complex.continuous_conj.comp (evalCF _).continuous).mul (evalCF _).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
 rw [←integral_finsetSum _ (fun i _=>H i)]
 simp_rw [hook_square_density]
 rw [integral_complex_ofReal]
 have E(s:S):diskQ s*(diskQ s/2-1/4)^2=diskQ s^3/4-diskQ s^2/4+diskQ s^1/16:=by ring
 simp_rw [E]
 let A:=fun s:S=>diskQ s^3/4
 let B:=fun s:S=>diskQ s^2/4
 let C':=fun s:S=>diskQ s^1/16
 have HA:Integrable A angular:=(disk_integrable 3).div_const 4
 have HB:Integrable B angular:=(disk_integrable 2).div_const 4
 have HC:Integrable C' angular:=(disk_integrable 1).div_const 16
 change Complex.ofReal (∫s:S,(A-B) s+C' s ∂angular)=_
 rw [integral_add (HA.sub HB) HC]
 change Complex.ofReal ((∫s:S,A s-B s ∂angular)+(∫s:S,C' s ∂angular))=_
 rw [integral_sub HA HB]
 unfold A B C'
 rw [integral_div,integral_div,integral_div,disk_moment,disk_moment,disk_moment]
 norm_num
 push_cast
 ring

#print axioms hook_square_density
#print axioms selected_hook_norm
end AdS5CFT4.Protected.MixedExchange.ThreeHook
