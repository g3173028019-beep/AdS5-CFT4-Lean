import AdS5CFT4.Moduli.LLMHoleBerryFlux
import AdS5CFT4.Moduli.LLMHoleLargeN
import AdS5CFT4.Moduli.LLMDiskMap
import AdS5CFT4.Protected.D3GiantBranches
/-! Boundary R charge is differentiated by rotating the *scalar matrix*
rather than rotating its external parameter. At the global AdS center the
same LLM radius fixes the expanded D3 sphere. The normalized expectation
of the actual superposition agrees with the fixed-radius classical probe
only in the macroscopic limit (not an exact charge eigenstate at finite N). -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Hole
open Real MeasureTheory Finset Filter Matrix MvPolynomial
open AdS5CFT4.Protected
open AdS5CFT4.Protected.Exterior (entries Polys)
open scoped ComplexConjugate BigOperators Topology
def fieldRotate(N:ℕ)(z u:ℂ):Polys N:=(Matrix.scalar (Fin N) (C z) - (C u : Polys N) • entries N).det
theorem rotate_matrix (N:ℕ)(z:ℂ){u:ℂ}(hn:u≠0):
    fieldRotate N z u=C (u^N)*insertion N (u⁻¹*z):=by
  rw [fieldRotate,det_literal,map_pow]
  have h:Matrix.scalar (Fin N) (C z) - (C u : Polys N) • entries N =
      (C u : Polys N) • (Matrix.scalar (Fin N) (C (u⁻¹*z))-entries N):=by
    rw [smul_sub];congr 1;ext i j
    by_cases e:i=j
    · subst j;simp only [Matrix.scalar_apply,Matrix.diagonal_apply_eq,Matrix.smul_apply,smul_eq_mul]
      rw [←map_mul,←mul_assoc,mul_inv_cancel₀ hn,one_mul]
    · simp [Matrix.scalar_apply,Matrix.diagonal_apply_ne _ e,e]
  rw [h,Matrix.det_smul,Fintype.card_fin]
theorem physical_scaling(N:ℕ)(z:ℂ){u:ℂ}(hn:u≠0):
    Gaussian.inner (insertion N z) (fieldRotate N z u)=
    (N.factorial:ℂ)*∑j∈range (N+1),((basisWeight j (‖z‖^2):ℝ):ℂ)*u^(N-j):=by
  rw [rotate_matrix N z hn]
  have e:=pair_coeff 1 (u^N) (insertion N z) (insertion N (u⁻¹*z))
  simp only [map_one,one_mul] at e
  rw [e,scaling,mul_left_comm,mul_sum];congr 1;apply sum_congr rfl;intro j hj
  have le:j≤N:=Nat.lt_succ_iff.mp (mem_range.mp hj)
  have v:u^N=u^j*u^(N-j):=by rw [←pow_add,Nat.add_sub_of_le le]
  rw [v,inv_pow];field_simp

theorem chargeMoment(N:ℕ)(z:ℂ):
    HasDerivAt (fun u:ℂ↦Gaussian.inner (insertion N z) (fieldRotate N z u)/
        Gaussian.inner (insertion N z) (insertion N z)) ((excited N (‖z‖^2):ℝ):ℂ) 1:=by
  let T:=‖z‖^2
  let G:=fun u:ℂ↦(N.factorial:ℂ)*∑j∈range (N+1),((basisWeight j T:ℝ):ℂ)*u^(N-j)
  let S:=∑j∈range (N+1),((N:ℝ)-(j:ℝ))*basisWeight j T
  have g:HasDerivAt G ((N.factorial:ℂ)*(S:ℂ)) 1:=by
    apply HasDerivAt.const_mul;unfold S;push_cast;apply HasDerivAt.fun_sum;intro j hj
    have le:j≤N:=Nat.lt_succ_iff.mp (mem_range.mp hj)
    convert (hasDerivAt_pow (N-j) (1:ℂ)).const_mul (basisWeight j T:ℂ) using 1 <;> simp [Nat.cast_sub le,mul_comm]
  have ev:(fun u:ℂ↦Gaussian.inner (insertion N z) (fieldRotate N z u))=ᶠ[𝓝 (1:ℂ)] G:=by
    filter_upwards [eventually_ne_nhds (one_ne_zero: (1:ℂ)≠0)] with u hu;exact physical_scaling N z hu
  apply ((g.congr_of_eventuallyEq ev).div_const (Gaussian.inner (insertion N z) (insertion N z))).congr_deriv
  rw [norm_gram,←probability_charge N T (sq_nonneg _)];push_cast
  have h:(N.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero N
  change ((N.factorial:ℂ)*(S:ℂ))/((N.factorial:ℂ)*(moment N 0 T:ℂ))=_
  rw [mul_div_mul_left _ _ h];simp [S]

/-- Genuine global D3 Hamiltonian saturation with the same normalized
radius as the center-height-zero LLM disk coordinate. -/
theorem probe_match {L θ:ℝ}(hL:0<L)(ht:0<θ)(hθ:θ<π/2) :
    let a:=(radius (L^2) 0 θ/L^2)^2
    Tendsto (fun N:ℕ↦excited N (a*N)/(N:ℝ)) atTop (𝓝 (sin θ^2)) ∧
      D3.SphereBPS (sin θ^2) (sin θ^2):=by
  dsimp only
  have eq:(radius (L^2) 0 θ/L^2)^2=cos θ^2:=by simp [radius,ne_of_gt hL]
  have co:0<cos θ:=cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hθ⟩
  have si:0<sin θ:=sin_pos_of_pos_of_lt_pi ht (by linarith [pi_pos])
  have sphere:=sin_sq_add_cos_sq θ
  rw [eq]
  constructor
  · convert sym_charge_limit (sq_pos_of_pos co) using 2
    rw [max_eq_left (by nlinarith [sq_nonneg (sin θ)])];linarith
  · exact (D3.sphere_radius (sq_pos_of_pos si)).2 ⟨rfl,by nlinarith [sq_nonneg (cos θ)]⟩
#print axioms chargeMoment
#print axioms probe_match
end AdS5CFT4.Moduli.LLM.Hole
