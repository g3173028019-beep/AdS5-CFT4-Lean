import AdS5CFT4.Protected.GiantDeterminantCenter
import AdS5CFT4.Protected.GiantDeterminantMeanEnergy
import AdS5CFT4.Perturbative.BMNTopology
import AdS5CFT4.Protected.NormalLinearIsometry
/-! Keep the maximal Z determinant as a U(N) operator, but remove
the X trace center exactly. Its protected center component does not
contribute to the one-loop numerator. No claim of a traceless-Z
heavy state, nor of diagonalization. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantLoop
open Finset Matrix MvPolynomial
open AdS5CFT4.Perturbative AdS5CFT4.Perturbative.BargmannTransport
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open scoped Classical ComplexConjugate
def projectedLight(N:ℕ):P N:=pairState N-C (N:ℂ)⁻¹*centerState N
def trX0(N:ℕ):Matrix (Fin N) (Fin N) (P N):=Xmat N-(C (N:ℂ)⁻¹*lin N)•1

theorem actual_traceless_light(N:ℕ)(hN:0<N):
 projectedLight N=giant N*(trX0 N*trX0 N).trace:=by
 have H:(Xmat N).trace=lin N:=by simp [Xmat,lin,obs,word]
 have K:((N:ℕ):P N)=C (N:ℂ):=by simp
 have E:(C ((N:ℂ)⁻¹):P N)*C (N:ℂ)=1:=by
  rw [←map_mul,inv_mul_cancel₀ (by exact_mod_cast hN.ne'),map_one]
 unfold projectedLight trX0 centerState
 rw [pairState,pair_trace]
 simp only [sub_mul,mul_sub,Matrix.trace_sub,Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul,
    Matrix.trace_smul,smul_eq_mul,Matrix.trace_one, Fintype.card_fin,H,K]
 linear_combination -(giant N*C (N:ℂ)⁻¹*lin N^2)*E

lemma center_pair_gram(N:ℕ):
 Gaussian.inner (centerState N) (pairState N)=2*(N:ℂ)*(N.factorial:ℂ):=by
 rw [←inner_conj,pair_center_gram]
 simp only [map_mul,Complex.conj_natCast]
 have T:conj (2:ℂ)=2:=by change conj ((2:ℕ):ℂ)=2;rw [Complex.conj_natCast];norm_num
 rw [T]

theorem projected_norm(N:ℕ)(hN:0<N):
 Gaussian.inner (projectedLight N) (projectedLight N)=2*((N:ℂ)^2-1)*(N.factorial:ℂ):=by
 unfold projectedLight
 simp only [BargmannTransport.inner_sub_left,BargmannTransport.inner_sub_right,inner_scalarL,
  inner_scalarR,pair_center_gram,center_pair_gram,center_norm,denominator,map_inv₀,Complex.conj_natCast]
 field_simp [show (N:ℂ)≠0 by exact_mod_cast hN.ne']
 ring

theorem same_vertex(N:ℕ):oneLoop (projectedLight N)=oneLoop (pairState N):=by
 rw [projectedLight,oneLoop_sub,BMN.loop_scale,center_protected,mul_zero,sub_zero]

theorem same_numerator(N:ℕ):
 Gaussian.inner (oneLoop (projectedLight N)) (projectedLight N)=
 Gaussian.inner (oneLoop (pairState N)) (pairState N):=by
 rw [same_vertex,projectedLight,BargmannTransport.inner_sub_right,inner_scalarR,
   oneLoop_hermitian (pairState N) (centerState N),center_protected]
 simp [Gaussian.inner_coeff]

theorem centered_mean(n:ℕ)(hn:0<n):
 (Gaussian.inner (oneLoop (projectedLight (n+1))) (projectedLight (n+1))).re/
  (Gaussian.inner (projectedLight (n+1)) (projectedLight (n+1))).re=4:=by
 rw [same_numerator,numerator,projected_norm _ (by omega)]
 simp only [pow_two,Nat.cast_add,Nat.cast_one,Complex.add_re,Complex.mul_re,Complex.sub_re,
   Complex.natCast_re,Complex.natCast_im,Complex.one_re,Complex.one_im]
 norm_num
 have H:(0:ℝ)<(n+1).factorial:=by positivity
 have K:(1:ℝ)≤n:=by exact_mod_cast hn
 have T:0<((n:ℝ)+1)^2-1:=by nlinarith [sq_nonneg ((n:ℝ)-1)]
 field_simp
 ring
#print axioms actual_traceless_light
#print axioms projected_norm
#print axioms centered_mean
end AdS5CFT4.Protected.GiantLoop
