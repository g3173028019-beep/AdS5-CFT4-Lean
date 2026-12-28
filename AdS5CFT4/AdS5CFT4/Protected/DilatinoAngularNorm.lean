import AdS5CFT4.SUSY.SchurIIBDilatinoMass
import AdS5CFT4.SUSY.SchurKillingBilinear
import AdS5CFT4.Protected.IIBInternalHarmonicNorm
import AdS5CFT4.Protected.S5SpectralFischerDecomposition

/-! Actual physical Hermitian norm of both selected S5 monogenic
spinor towers, with the exact original seed v4=(1,0,0,i), norm² 2.
The opposite branch multiplies by the actual unit-normal Clifford
matrix, whose Hermitian unitarity is proved. The true round angular
integral is reused, without borrowing the two-form's tensor norm. -/
noncomputable section
namespace AdS5CFT4.Protected.Dilatino
open AdS5CFT4.SUSY.SphereSpin AdS5CFT4.SUSY.SpinBilinear AdS5CFT4.Protected.RoundFive Matrix Finset MeasureTheory Complex Real
open scoped BigOperators
open AdS5CFT4.SUSY.SchurKK in
lemma gamma5_hermitian(i:Fin 5):(AdS5CFT4.SUSY.SchurKK.Γ i)ᴴ=AdS5CFT4.SUSY.SchurKK.Γ i:=by
  fin_cases i <;>ext a b <;>rcases a with a|a <;>rcases b with b|b <;>fin_cases a <;>fin_cases b <;>
  norm_num [Γ,radial,off,fourth,sig,AdS5CFT4.SUSY.pauli,Matrix.conjTranspose_apply,Matrix.one_apply]
lemma gamma6_hermitian(i:Fin 6):(γ i)ᴴ=γ i:=by
  refine Fin.lastCases ?_ (fun j=>?_) i
  · rw [gamma_last];ext a b;rcases a with a|a <;>rcases b with b|b <;>simp [sixth,Matrix.conjTranspose_apply,Matrix.one_apply,eq_comm]
    all_goals by_cases H:a=b <;>simp [H]
  · rw [gamma_cast];ext a b;rcases a with a|a <;>rcases b with b|b <;>
      simp [AdS5CFT4.SUSY.SphereSpin.lift,Matrix.conjTranspose_apply,show ∀a b,star (AdS5CFT4.SUSY.SchurKK.Γ j b a)=AdS5CFT4.SUSY.SchurKK.Γ j a b from fun a b=>congrFun (congrFun (gamma5_hermitian j) a) b]
lemma real6_star(s:S)(i:Fin 6):star (real6 s i)=real6 s i:=by fin_cases i <;>simp [real6]
lemma real_slash_hermitian(s:S):(slash (real6 s))ᴴ=slash (real6 s):=by
  unfold slash
  simp_rw [Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,gamma6_hermitian,real6_star]
lemma real6_unit(s:S):inner (real6 s) (real6 s)=1:=by
  have H:=AdS5CFT4.Protected.S5Spectral.true_radius_eval s
  simpa [AdS5CFT4.SUSY.SphereSpin.inner,AdS5CFT4.Protected.KK.Polarization.radiusSq,pow_two] using H
lemma real_phase(s:S):Z (real6 s)=s.val 0:=by rw [Z,polarized_phase];unfold real6;apply Complex.ext <;>simp
lemma v0_norm:pair v0 v0 (1:Mat6)=(2:ℂ):=by
  norm_num [v0,v4,pair,Matrix.one_apply,Fintype.sum_sum_type,Fin.sum_univ_two,Complex.I_mul_I]
lemma w0_norm:pair w0 w0 (1:Mat6)=(2:ℂ):=by
  norm_num [w0,v4,pair,Matrix.one_apply,Fintype.sum_sum_type,Fin.sum_univ_two,Complex.I_mul_I]
lemma actual_mode_norm(k:ℕ)(s:S)(w:Spin6→ℂ)(hw:pair w w (1:Mat6)=2):
    pair (mode w k (real6 s)) (mode w k (real6 s)) 1=2*((normSq (s.val 0)^k:ℝ):ℂ):=by
  unfold mode
  rw [real_phase,pair_left_smul,pair_right_smul,hw,←mul_assoc,star_pow,←mul_pow]
  have E:star (s.val 0)*s.val 0=(normSq (s.val 0):ℂ):=normSq_eq_conj_mul_self.symm
  rw [E]
  push_cast;ring
theorem heavy_measured_density(k:ℕ)(s:S):pair (spinor k (real6 s)) (spinor k (real6 s)) 1=2*((normSq (s.val 0)^k:ℝ):ℂ):=
  actual_mode_norm k s v0 v0_norm
theorem light_measured_density(k:ℕ)(s:S):pair (posMode k (real6 s)) (posMode k (real6 s)) 1=2*((normSq (s.val 0)^k:ℝ):ℂ):=by
  unfold posMode
  rw [left_mul,right_mul,real_slash_hermitian,mul_one,normal_square _ (real6_unit s)]
  exact actual_mode_norm k s w0 w0_norm
theorem heavy_angular_norm(k:ℕ):
    (∫s:S,pair (spinor k (real6 s)) (spinor k (real6 s)) 1 ∂angular)=((4*π^3/((k:ℝ)+1)/(k+2):ℝ):ℂ):=by
  simp_rw [heavy_measured_density]
  rw [integral_const_mul,integral_complex_ofReal,AdS5CFT4.Protected.KK.InternalTwo.scalar_norm_integral]
  push_cast;ring
theorem light_angular_norm(k:ℕ):
    (∫s:S,pair (posMode k (real6 s)) (posMode k (real6 s)) 1 ∂angular)=((4*π^3/((k:ℝ)+1)/(k+2):ℝ):ℂ):=by
  simp_rw [light_measured_density]
  rw [integral_const_mul,integral_complex_ofReal,AdS5CFT4.Protected.KK.InternalTwo.scalar_norm_integral]
  push_cast;ring
#print axioms heavy_angular_norm
#print axioms light_angular_norm
end AdS5CFT4.Protected.Dilatino
