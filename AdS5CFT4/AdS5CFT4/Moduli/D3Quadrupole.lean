import AdS5CFT4.Moduli.D3ExteriorDictionary
import Mathlib.Algebra.Polynomial.Coeff

/-! The dipole is precisely the centre of mass and vanishes for SU(N).
The quadrupole is the twenty-dimensional symmetric traceless tidal
moment in six dimensions, not the trace scalar (Konishi singlet).
These are literal coefficients of the convergent harmonic expansion. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multipoles
open Matrix Polynomial Finset
open scoped BigOperators Polynomial
variable {R:Type*} [CommRing R]
private theorem CoNat (n:ℕ) : Polynomial.C (n:R)=(n:R[X]):=map_natCast _ _
theorem raw_monopole (b c:R):gegen 0 b c=1 := by simp [gegen,approxG,geom2]
theorem raw_dipole (b c:R):gegen 1 b c=4*b := by
  have e:approxG 1 b c=1+C (4*b)*X+C (-2*c)*X^2 := by
    simp [approxG,geom2,arg,sum_range_succ,map_mul]; norm_num1 <;> simp only [show C (2:R)=(2:R[X]) from CoNat 2,show C (3:R)=(3:R[X]) from CoNat 3,show C (4:R)=(4:R[X]) from CoNat 4,show C (12:R)=(12:R[X]) from CoNat 12] <;> ring
  simp only [gegen,e,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_one]; norm_num
theorem raw_quadrupole (b c:R):gegen 2 b c=12*b^2-2*c := by
  have e:approxG 2 b c=1+C (4*b)*X+C (12*b^2-2*c)*X^2+C (-12*b*c)*X^3+C (3*c^2)*X^4 := by
    simp [approxG,geom2,arg,sum_range_succ,map_mul]; norm_num1 <;> simp only [show C (2:R)=(2:R[X]) from CoNat 2,show C (3:R)=(3:R[X]) from CoNat 3,show C (4:R)=(4:R[X]) from CoNat 4,show C (12:R)=(12:R[X]) from CoNat 12] <;> ring
  simp only [gegen,e,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_one]; norm_num

def quadTensor {K:ℕ} (P:Fin K→D3Transverse) (Q:Fin K→ℝ) (i j:Fin 6):ℝ :=
  ∑a,Q a*(12*P a i*P a j-2*(if i=j then ‖P a‖^2 else 0))
theorem quad_trace {K:ℕ} (P:Fin K→D3Transverse) (Q:Fin K→ℝ):∑i,quadTensor P Q i i=0 := by
  unfold quadTensor; rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro a _
  simp only [ite_true,←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  have e:∑i,12*P a i*P a i=12*transverseSq (P a):=by
    simp only [transverseSq,Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  rw [e,transverseSq_norm]; ring

theorem central_dipole {N:ℕ} (α:ℝ) (x:Positions N) (su:∀I,∑a,x a I=0) (q:Polar) (Q:ℝ):
    moment (fun a↦branePosition α (x a)) (fun _↦Q) q 1=0 := by
  simp only [moment,raw_dipole,brane_dot,mul_assoc,←Finset.mul_sum]
  have ce:∑a,polarRoot q (x a)=0 := by
    simp only [polarRoot]; rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro i _
    rw [←Finset.mul_sum,←Complex.ofReal_sum,su i]; simp
  rw [ce]; ring

#print axioms raw_quadrupole
#print axioms quad_trace
#print axioms central_dipole
end AdS5CFT4.Moduli.Multipoles
