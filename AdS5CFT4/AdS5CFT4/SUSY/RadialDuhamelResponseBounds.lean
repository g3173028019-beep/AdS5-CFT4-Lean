import AdS5CFT4.SUSY.RadialDuhamelHSInvariant
/-! Uniform positive-time physical radial transfer and measured
marginal response bounds from the literal finite Hermitian
spectral read. They are gap-free, so remain valid even at
actual degeneracies and crossings in the regulated packet. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialDuhamel
open NormedSpace BigOperators Matrix Real FiniteSchur Finset
open scoped Matrix.Norms.Operator
variable {I:Type*}[Fintype I][DecidableEq I]

lemma actual_spectral_state_size(H:HMat I)(h:H.IsHermitian)(v:Option I→ℂ):
    stateSize (spectralVector H h v)=stateSize v:=by
  unfold stateSize
  rw [actual_spectral_vector_norm]

theorem actual_radial_transfer_bound(H:HMat I)(h:H.IsHermitian)(τ a:ℝ)(hτ:0≤τ)
    (G:∀i,a≤h.eigenvalues i)(u v:Option I→ℂ):
    ‖mixedRead u (exp (-τ • H)) v‖≤Real.exp (-τ*a)*stateSize u*stateSize v:=by
  rw [actual_radial_spectral_source H h]
  let x:=spectralVector H h u
  let y:=spectralVector H h v
  have A:‖∑i,star (x i)*(Real.exp (-τ*h.eigenvalues i):ℂ)*y i‖≤
      Real.exp (-τ*a)*∑i,‖x i‖*‖y i‖:=by
    apply (norm_sum_le _ _).trans
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    simp only [norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
    have Q:Real.exp (-τ*h.eigenvalues i)≤Real.exp (-τ*a):=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (G i) (neg_nonpos.mpr hτ))
    have R:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Q (norm_nonneg (x i))) (norm_nonneg (y i))
    convert R using 1 <;> ring
  have B:∑i,‖x i‖*‖y i‖≤stateSize u*stateSize v:=by
    have C:=Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i=>‖x i‖) (fun i=>‖y i‖)
    have P:∑i,‖x i‖^2=normVecSq x:=by simp [normVecSq,Complex.normSq_eq_norm_sq]
    have Q:∑i,‖y i‖^2=normVecSq y:=by simp [normVecSq,Complex.normSq_eq_norm_sq]
    rw [P,Q] at C
    change _≤stateSize x*stateSize y at C
    rw [actual_spectral_state_size,actual_spectral_state_size] at C
    exact C
  change ‖∑i,star (x i)*(Real.exp (-τ*h.eigenvalues i):ℂ)*y i‖≤_
  exact A.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left B (Real.exp_nonneg _))

theorem actual_marginal_insertion_bound(H:HMat I)(h:H.IsHermitian)(C:HMat I)(τ a:ℝ)(hτ:0≤τ)
    (G:∀i,a≤h.eigenvalues i)(u v:Option I→ℂ):
    ‖mixedRead u ((2*π^2*τ:ℝ) • insert (-τ • H) C (-τ • H)) v‖≤
      (2*π^2*τ*Real.exp (-τ*a))*measuredMatrixSize C*stateSize u*stateSize v:=by
  rw [actual_radial_spectral_insertion H h C]
  let x:=spectralVector H h u
  let y:=spectralVector H h v
  let Q:=spectralRotate H h C
  let m:=2*π^2*τ*Real.exp (-τ*a)
  have hn:0≤m:=by unfold m;positivity
  have A:‖∑i,∑j,star (x i)*((2*π^2:ℝ)*Q i j*(transitionKernel τ (h.eigenvalues i) (h.eigenvalues j):ℂ))*y j‖≤
      m*pairAbsRead Q x y:=by
    apply (norm_sum_le _ _).trans
    unfold pairAbsRead
    simp_rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro j _
    have K:=transitionKernel_upper τ (h.eigenvalues i) (h.eigenvalues j) a hτ (G i) (G j)
    have N:=transitionKernel_nonneg τ (h.eigenvalues i) (h.eigenvalues j) hτ
    simp only [norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg π),abs_of_nonneg N]
    have P:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left K
      (show 0≤‖x i‖*(2*π^2)*‖Q i j‖ by positivity)) (norm_nonneg (y j))
    unfold m
    convert P using 1 <;> ring
  have L:=actual_pair_abs_bound Q x y
  change _≤measuredMatrixSize Q*stateSize x*stateSize y at L
  rw [actual_spectral_HS_invariant,actual_spectral_state_size,actual_spectral_state_size] at L
  change ‖∑i,∑j,star (x i)*((2*π^2:ℝ)*Q i j*(transitionKernel τ (h.eigenvalues i) (h.eigenvalues j):ℂ))*y j‖≤_
  exact A.trans (by simpa only [m,mul_assoc] using mul_le_mul_of_nonneg_left L hn)

#print axioms actual_radial_transfer_bound
#print axioms actual_marginal_insertion_bound
end AdS5CFT4.SUSY.RadialDuhamel
