import AdS5CFT4.Localization.DefectTopFunctional
/-! Exact inverse-coordinate-square response of each odd Hermite
orbital. Divide the actual odd polynomial by X using the Hermite
recurrence, and derive the Gaussian norm recursively by the measured
orthogonality of the independent even orbitals. -/
noncomputable section
open Real Polynomial Finset MeasureTheory ProbabilityTheory
namespace AdS5CFT4.Localization.RootBorel
open AdS5CFT4.Localization DefectTopFunctional

def oddDiv:ℕ→ℝ[X]
|0=>1
|j+1=>hermiteR (2*(j+1))-C ((2*(j+1):ℕ):ℝ)*(oddDiv j)
theorem odd_exact(j:ℕ):X*oddDiv j=hermiteR (2*j+1):=by
  induction j with
  |zero=>norm_num [oddDiv,hermiteR_raise,hermiteR_zero]
  |succ j ih=>
    have E:2*(j+1)=(2*j+1)+1:=by omega
    have D:(hermiteR (2*(j+1))).derivative=C ((2*(j+1):ℕ):ℝ)*hermiteR (2*j+1):=by
      rw [E,hermiteR_lower]
    calc
      X*oddDiv (j+1)=X*hermiteR (2*(j+1))-C ((2*(j+1):ℕ):ℝ)*(X*oddDiv j):=by rw [oddDiv];ring
      _=X*hermiteR (2*(j+1))-(hermiteR (2*(j+1))).derivative:=by rw [ih,D]
      _=hermiteR (2*(j+1)+1):=(hermiteR_raise _).symm

lemma g_hermite(a b:ℕ):gaussian (hermiteR a*hermiteR b)=if a=b then a.factorial else 0:=by
  simpa [gaussian,hermiteGram] using hermiteGram_zero_source a b
lemma odd_cross(j m:ℕ)(M:2*j < m):gaussian (hermiteR m*oddDiv j)=0:=by
  induction j with
  |zero=>
    have M0:m≠0:=by omega
    simpa [oddDiv,hermiteR_zero,M0] using g_hermite m 0
  |succ j ih=>
    rw [oddDiv,mul_sub,map_sub,g_hermite,if_neg (by omega)]
    rw [show hermiteR m*(C ((2*(j+1):ℕ):ℝ)*oddDiv j)=(2*(j+1:ℕ):ℝ) • (hermiteR m*oddDiv j) by rw [Polynomial.smul_eq_C_mul];push_cast;ring,map_smul,ih (by omega),smul_zero,sub_zero]
    norm_num

theorem odd_norm(j:ℕ):gaussian ((oddDiv j)^2)=((2*j+1).factorial:ℝ):=by
  induction j with
  |zero=>simpa [oddDiv,hermiteR_zero] using g_hermite 0 0
  |succ j ih=>
    rw [oddDiv]
    let a:=2*(j+1:ℕ)
    have A:(hermiteR a-C (a:ℝ)*oddDiv j)^2=hermiteR a*hermiteR a-(2*(a:ℝ)) • (hermiteR a*oddDiv j)+(a:ℝ)^2 • (oddDiv j)^2:=by
      simp only [Polynomial.smul_eq_C_mul,map_mul,map_pow,map_ofNat]
      ring
    change gaussian ((hermiteR a-C (a:ℝ)*oddDiv j)^2)=_
    rw [A,map_add,map_sub,map_smul,map_smul,g_hermite,if_pos rfl,odd_cross j a (by unfold a;omega),smul_zero,sub_zero,ih]
    simp only [smul_eq_mul]
    have H:a=2*j+1+1:=by unfold a;omega
    have K:2*(j+1)+1=a+1:=by unfold a;omega
    have F:a.factorial=a*(2*j+1).factorial:=by conv_lhs=>rw [H,Nat.factorial_succ,←H]
    have F2:(a+1).factorial=(a+1)*a*(2*j+1).factorial:=by rw [Nat.factorial_succ,F];ring
    simp only [K,F2,F,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    ring


theorem actual_inverse(j:ℕ):
    (∫x:ℝ,x⁻¹^2*((hermiteR (2*j+1)).eval x)^2 ∂stdGaussian)=((2*j+1).factorial:ℝ):=by
  rw [←odd_norm j]
  change (∫x:ℝ,x⁻¹^2*((hermiteR (2*j+1)).eval x)^2 ∂stdGaussian)=gaussianPoly ((oddDiv j)^2) 0
  unfold gaussianPoly
  simp only [zero_mul,exp_zero,mul_one,eval_pow]
  apply integral_congr_ae
  have N:∀ᵐx:ℝ ∂stdGaussian,x≠0:=by
    unfold stdGaussian
    apply ae_iff.2
    apply gaussianReal_absolutelyContinuous 0 (by norm_num)
    simp
  filter_upwards [N] with x X0
  rw [←odd_exact,eval_mul,eval_X,mul_pow]
  field_simp [X0]
#print axioms odd_norm
#print axioms actual_inverse
end AdS5CFT4.Localization.RootBorel
