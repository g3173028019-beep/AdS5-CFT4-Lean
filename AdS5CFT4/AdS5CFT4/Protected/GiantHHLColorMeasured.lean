import AdS5CFT4.Protected.GiantHHLColorOperators
/-! Restored exact finite-N raw mixed trace insertions, computed in the
original Gaussian Hilbert product. The 4 contiguous and 2 alternating
cyclic quartic words have distinct color factors; the three cubic words
are conjugate adjacent-charge transitions, not equal-charge insertions. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantHHL.Color
open Finset MvPolynomial Exterior MeasureTheory
open AdS5CFT4.Perturbative.BargmannTransport
open scoped ComplexConjugate
variable {N:ℕ}
def fNorm(N J:ℕ):ℂ:=(N.choose J*J.factorial:ℕ)
lemma fNorm_step(N J:ℕ):fNorm N (J+1)=(N-J:ℕ)*fNorm N J:=by
 unfold fNorm
 have h:=Nat.choose_succ_right_eq N J
 rw [Nat.factorial_succ,←Nat.mul_assoc,h]
 push_cast;ring
lemma inner_scale_right(c:ℂ)(F G:Polys N):Gaussian.inner F (C c*G)=c*Gaussian.inner F G:=by
 unfold Gaussian.inner
 simp only [map_mul,eval_C]
 simp_rw [show ∀a b:ℂ,a*(c*b)=c*(a*b) by intros;ring]
 rw [integral_const_mul]
lemma inner_scale_left(c:ℂ)(F G:Polys N):Gaussian.inner (C c*F) G=conj c*Gaussian.inner F G:=by
 rw [←inner_conj G (C c*F),inner_scale_right,map_mul,inner_conj]
theorem Wstar_measured(N J:ℕ):
 Gaussian.inner (W (column N J)) (column N (J+1))= -(J:ℂ)*fNorm N (J+1):=by
 rw [W_adjoint,Wstar_column]
 have eq: -(((N-J)*J:ℕ) • column N J)=C (-((N-J:ℕ):ℂ)*(J:ℂ))*column N J:=by
  simp only [nsmul_eq_mul,map_mul,Nat.cast_mul,map_neg,neg_mul,map_natCast] <;>ring
 rw [eq,inner_scale_right,column_norm,fNorm_step]
 unfold fNorm;ring
theorem adjacent_measured(N J:ℕ):
 Gaussian.inner (adjacent (column N (J+1))) (column N (J+1))=
 (J:ℂ)*((N-J:ℕ):ℂ)*fNorm N (J+1):=by
 rw [adjacent_column]
 have eq: -((N-J:ℕ) • W (column N J))=C (-((N-J:ℕ):ℂ))*W (column N J):=by simp [←C_mul']
 rw [eq,inner_scale_left,Wstar_measured]
 simp;ring
theorem alternating_measured(N J:ℕ):
 Gaussian.inner (alternating (column N J)) (column N J)=
 -(J:ℂ)*((J:ℂ)-1)*fNorm N J:=by
 rw [alternating_column,←neg_mul,←map_neg,inner_scale_left,column_norm]
 simp [fNorm] <;>ring
def cubicWord (F:Polys N):Polys N:=3*W F
def quarticWord (F:Polys N):Polys N:=4*adjacent F+2*alternating F
theorem three_color(N J:ℕ):
 Gaussian.inner (cubicWord (column N J)) (column N (J+1))=
 -3*(J:ℂ)*fNorm N (J+1):=by
 unfold cubicWord
 rw [show (3:Polys N)=C (3:ℂ) by exact (map_ofNat C 3).symm,inner_scale_left,Wstar_measured]
 simp only [map_ofNat];ring
theorem four_color(N J:ℕ):
 Gaussian.inner (quarticWord (column N (J+1))) (column N (J+1))=
 (4*(J:ℂ)*((N-J:ℕ):ℂ)-2*((J:ℂ)+1)*(J:ℂ))*fNorm N (J+1):=by
 unfold quarticWord
 rw [AdS5CFT4.Perturbative.BargmannTransport.inner_add_left,show (4:Polys N)=C (4:ℂ) by exact (map_ofNat C 4).symm,show (2:Polys N)=C (2:ℂ) by exact (map_ofNat C 2).symm,
   inner_scale_left,inner_scale_left,adjacent_measured,alternating_measured]
 push_cast;simp only [map_ofNat];ring
end AdS5CFT4.Protected.GiantHHL.Color
#print axioms AdS5CFT4.Protected.GiantHHL.Color.three_color
#print axioms AdS5CFT4.Protected.GiantHHL.Color.four_color
