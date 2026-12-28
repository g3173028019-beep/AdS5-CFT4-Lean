import AdS5CFT4.Protected.TracelessDoubleQuadraticNorm

/-! The genuine finite-rank charge-four SU(N) single-particle
Gram-Schmidt projection. Orthogonalization uses the two original
measured trace polynomials and their exact Gram, not a planar
normalization or an assumed Schur-weight formula. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open AdS5CFT4.Perturbative.BargmannTransport (inner_conj)
open scoped ComplexConjugate

def double2(N:ℕ):P N:=tTrace N 2*tTrace N 2
def spoCoefficient(N:ℕ):ℂ:=(2*(N:ℂ)^2-3)/((N:ℂ)*((N:ℂ)^2+1))
def spo4(N:ℕ):P N:=tTrace N 4-C (spoCoefficient N)*double2 N

lemma rank_sum_ne(N:ℕ):(N:ℂ)^2+1≠0:=by
 rw [show (N:ℂ)^2+1=(((N:ℝ)^2+1:ℝ):ℂ) by push_cast;rfl]
 exact_mod_cast (show (N:ℝ)^2+1≠0 by positivity)
lemma real_spo_coefficient(N:ℕ):conj (spoCoefficient N)=spoCoefficient N:=by
 simp only [spoCoefficient,map_div₀,map_mul,map_pow,map_sub,map_add,map_ofNat,map_natCast,map_one]

theorem double_coefficient{N:ℕ}(hN:2≤N):
 spoCoefficient N=Gaussian.inner (tTrace N 4) (double2 N)/Gaussian.inner (double2 N) (double2 N):=by
 have hp:0<N:=by omega
 have R:(N:ℂ)^2-1≠0:=by
  have hn:(2:ℝ)≤N:=by exact_mod_cast hN
  have h:(N:ℝ)^2-1≠0:=by nlinarith
  exact_mod_cast h
 unfold double2 spoCoefficient
 rw [su_mixed4 hp,su_double_norm hp]
 field_simp [rank_sum_ne N,R,show (N:ℂ)≠0 by exact_mod_cast hp.ne'] <;>ring

theorem orthogonal_double{N:ℕ}(hN:0<N):Gaussian.inner (spo4 N) (double2 N)=0:=by
 unfold spo4
 rw [Perturbative.BargmannTransport.inner_sub_left,inner_scalarL,real_spo_coefficient]
 unfold double2 spoCoefficient
 rw [su_mixed4 hN,su_double_norm hN]
 field_simp [rank_sum_ne N,show (N:ℂ)≠0 by exact_mod_cast hN.ne'] <;>ring

lemma mixed_reverse{N:ℕ}(hN:0<N):Gaussian.inner (double2 N) (tTrace N 4)=8*((N:ℂ)^2-1)*(2*(N:ℂ)^2-3)/N:=by
 rw [←inner_conj]
 unfold double2
 rw [su_mixed4 hN]
 simp only [map_mul,map_sub,map_div₀,map_pow,map_natCast,map_ofNat,map_one]

theorem actual_spo_norm{N:ℕ}(hN:0<N):Gaussian.inner (spo4 N) (spo4 N)=
 4*((N:ℂ)^2-1)*((N:ℂ)^2-4)*((N:ℂ)^2-9)/((N:ℂ)^2+1):=by
 calc _=Gaussian.inner (spo4 N) (tTrace N 4):=by
       change Gaussian.inner (spo4 N) (tTrace N 4-C (spoCoefficient N)*double2 N)=_
       rw [Perturbative.BargmannTransport.inner_sub_right,inner_scalarR,orthogonal_double hN,mul_zero,sub_zero]
      _=_:=by
       unfold spo4
       rw [Perturbative.BargmannTransport.inner_sub_left,inner_scalarL,real_spo_coefficient,su_norm4 hN,mixed_reverse hN]
       unfold spoCoefficient
       field_simp [rank_sum_ne N,show (N:ℂ)≠0 by exact_mod_cast hN.ne'] <;>ring

theorem absent_two:spo4 2=0:=by
 apply (Gaussian.inner_self_zero_iff _).mp
 rw [actual_spo_norm (by norm_num)];norm_num
theorem absent_three:spo4 3=0:=by
 apply (Gaussian.inner_self_zero_iff _).mp
 rw [actual_spo_norm (by norm_num)];norm_num

theorem nonzero_four{N:ℕ}(hN:4≤N):spo4 N≠0:=by
 have h:(4:ℝ)≤N:=by exact_mod_cast hN
 have hpos:0<4*((N:ℝ)^2-1)*((N:ℝ)^2-4)*((N:ℝ)^2-9)/((N:ℝ)^2+1):=by
  exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (by nlinarith)) (by nlinarith)) (by nlinarith)) (by positivity)
 intro E
 have F:=actual_spo_norm (N:=N) (by omega)
 rw [E] at F
 have G:Gaussian.inner (0:P N) 0=0:=by simp [Gaussian.inner_coeff]
 rw [G] at F
 have K:4*((N:ℂ)^2-1)*((N:ℂ)^2-4)*((N:ℂ)^2-9)/((N:ℂ)^2+1)=
    ((4*((N:ℝ)^2-1)*((N:ℝ)^2-4)*((N:ℝ)^2-9)/((N:ℝ)^2+1):ℝ):ℂ):=by push_cast;rfl
 rw [K] at F
 exact hpos.ne' (by exact_mod_cast F.symm)

#print axioms double_coefficient
#print axioms actual_spo_norm
#print axioms absent_two
#print axioms absent_three
#print axioms nonzero_four
end AdS5CFT4.Protected.OneBridge
