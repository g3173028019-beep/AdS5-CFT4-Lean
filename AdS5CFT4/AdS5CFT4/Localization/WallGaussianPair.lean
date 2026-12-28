import AdS5CFT4.Localization.WallWeylSource
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
/-! # Evaluate the finite Weyl source in a 4d hemisphere Gaussian
Everything here is on SU(N)'s traceless Cartan with its Euclidean
Lebesgue measure. No U(1) mode is deleted after a full-space calculation. -/
open Real Finset Matrix MeasureTheory
open scoped Topology RealInnerProductSpace
noncomputable section
namespace AdS5CFT4.Localization.WallGaussianPair
open WallCartan WallHyper WallRootLimit WallWeylSource
def W {n:ℕ}(s:ℂ)(x:C n):=Complex.exp (-(π:ℂ)*s*((‖x‖^2:ℝ):ℂ))
def z (n:ℕ)(s:ℂ):=(s⁻¹)^((Module.finrank ℝ (C n):ℂ)/2:ℂ)
theorem pos {s:ℂ}(S:0<s.re):0<((π:ℂ)*s).re:=by simpa [Complex.mul_re] using mul_pos pi_pos S
theorem kernel {n:ℕ}(s:ℂ)(x m:C n):chi x m*W s x=
  Complex.exp (-((π:ℂ)*s)*(‖x‖:ℂ)^2+iq*((inner ℝ m x):ℂ)):=by
  unfold chi W iq q;rw [←Complex.exp_add,real_inner_comm x m];congr 1;push_cast;ring
theorem L1 {n:ℕ}{s:ℂ}(S:0<s.re)(m:C n):Integrable (fun x:C n ↦chi x m*W s x):=by
  simp_rw [kernel];exact GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (pos S) iq m
theorem gaussian {n:ℕ}{s:ℂ}(S:0<s.re)(m:C n):
    (∫x:C n,chi x m*W s x)=z n s*W s⁻¹ m:=by
  have P:(π:ℂ)≠0:=by exact_mod_cast pi_ne_zero
  have S':s≠0:=by intro H;rw [H] at S;simp at S
  simp_rw [kernel];rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add (pos S),
     show (π:ℂ)/(π*s)=s⁻¹ by field_simp]
  unfold z W;congr 2
  unfold iq q;push_cast;field_simp [S',P];ring_nf;simp [Complex.I_sq]
theorem shift {n:ℕ}(x m a:C n)(t:ℝ):chi x (m+t•a)=chi x m*Complex.exp (iq*t*((inner ℝ a x):ℂ)):=by
  unfold chi iq q;rw [←Complex.exp_add,inner_add_right,real_inner_smul_right x a t,real_inner_comm x a];congr 1;push_cast;ring
theorem square {n:ℕ}(s:ℂ)(m a:C n)(t:ℝ):W s⁻¹ (m+t•a)=
    W s⁻¹ m*Complex.exp (-(π:ℂ)*s⁻¹*(t:ℂ)^2*((‖a‖^2:ℝ):ℂ))*Complex.exp ((-(q:ℂ)/s)*(t:ℂ)*((inner ℝ a m):ℂ)):=by
  unfold W q;rw [←Complex.exp_add,←Complex.exp_add,norm_add_sq_real,real_inner_smul_right m a t,real_inner_comm m a,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  congr 1;push_cast;ring
def spur (n:ℕ)(s:ℂ)(t:ℝ):=Complex.exp (-(π:ℂ)*s⁻¹*(t:ℂ)^2*((‖ρ n‖^2:ℝ):ℂ))
theorem finite {n:ℕ}{s:ℂ}(S:0<s.re)(m:C n)(t:ℝ):
    (∫x:C n,chi x m*W s x*raw iq t x)=z n s*W s⁻¹ m*spur n s t*raw (-(q:ℂ)/s) t m:=by
  have A(x:C n):chi x m*W s x*raw iq t x=∑p:Equiv.Perm (Fin n),eps p*(chi x (m+t•weyl p (ρ n))*W s x):=by
    rw [WallWeylSource.expand,mul_sum];apply sum_congr rfl;intro p _;rw [shift];ring
  simp_rw [A];rw [integral_finsetSum _ (fun p _ ↦(L1 S _).const_mul _)]
  simp_rw [integral_const_mul,gaussian S,square,LinearIsometryEquiv.norm_map,WallWeylSource.expand]
  unfold spur;rw [mul_sum];apply sum_congr rfl;intro p _;ring
theorem divided {n:ℕ}{s:ℂ}(S:0<s.re)(m:C n){t:ℝ}(T:t≠0):
    (∫x:C n,chi x m*W s x*scaled iq t x)=z n s*W s⁻¹ m*spur n s t*scaled (-(q:ℂ)/s) t m:=by
  have A:=finite S m t
  simp_rw [confluent] at A
  have E(x:C n):chi x m*W s x*((t:ℂ)^(n.choose 2)*scaled iq t x)=(t:ℂ)^(n.choose 2)*(chi x m*W s x*scaled iq t x):=by ring
  simp_rw [E,integral_const_mul] at A
  apply mul_left_cancel₀ (pow_ne_zero (n.choose 2) (show (t:ℂ)≠0 by exact_mod_cast T))
  linear_combination A
#print axioms divided
end AdS5CFT4.Localization.WallGaussianPair
