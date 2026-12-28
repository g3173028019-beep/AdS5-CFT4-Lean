import AdS5CFT4.Localization.TTStarToda
import Mathlib.LinearAlgebra.Matrix.Block
/-! # Exact finite Hankel determinants of the selected sphere-source tower
The raw moments (not already diagonal chiral correlators) define the
sphere two-point matrix, whose curvature mixing is triangularly removed
by the actual monic orthogonal tower. The normalized extremal metric is
the determinant quotient, not a replacement of the unprojected sphere
correlator by a flat-space one. The latter Ward identification remains
an external physical input.
-/
noncomputable section
open Real Polynomial Finset Matrix
namespace AdS5CFT4.Localization.TTStarHankel
open TTStarRadialMeasure TTStarRadialPolynomial TTStarLaguerreTower TTStarToda

def moments(a:ℝ)(r:ℕ):Matrix (Fin r) (Fin r) ℝ:=fun i j↦rising a (i.val+j.val)
def lower(a:ℝ)(r:ℕ):Matrix (Fin r) (Fin r) ℝ:=fun i j↦(P a i.val).coeff j.val
theorem lower_det(a:ℝ)(r:ℕ):(lower a r).det=1:=by
  have T:(lower a r).IsLowerTriangular:=by
    intro i j IJ
    exact (topCoeff a i.val).2 j.val IJ
  rw [Matrix.det_of_isLowerTriangular _ T]
  simp only [Matrix.diag_apply,lower,(topCoeff a _).1,prod_const_one]

theorem finite_expand(a:ℝ)(r:ℕ)(i:Fin r):
    P a i.val=∑k:Fin r,C (lower a r i k)*X^k.val:=by
  change P a i.val=∑k:Fin r,C ((P a i.val).coeff k.val)*X^k.val
  rw [Fin.sum_univ_eq_sum_range (fun k:ℕ↦C ((P a i.val).coeff k)*X^k) r]
  exact (P a i.val).as_sum_range_C_mul_X_pow' (by rw [degree];exact i.isLt)

def h(a:ℝ)(i:ℕ):ℝ:=(i.factorial:ℝ)*rising a i

theorem actual_congruence{N:ℕ}(H:1<N){y:ℝ}(Y:0<y)(r:ℕ):
    lower (shape N) r * moments (shape N) r * (lower (shape N) r)ᵀ =
      Matrix.diagonal (fun i:Fin r↦h (shape N) i.val):=by
  ext i j
  have E:read H Y (P (shape N) i.val*P (shape N) j.val)=
      (lower (shape N) r * moments (shape N) r * (lower (shape N) r)ᵀ) i j:=by
    have Z: P (shape N) i.val*P (shape N) j.val=
        ∑s:Fin r,∑t:Fin r,(lower (shape N) r i s * lower (shape N) r j t)•X^(s.val+t.val):=by
      rw [finite_expand _ r i,finite_expand _ r j,sum_mul]
      simp_rw [mul_sum]
      apply sum_congr rfl;intro s _
      apply sum_congr rfl;intro t _
      rw [Polynomial.smul_eq_C_mul,map_mul,pow_add]
      ring
    rw [Z,map_sum]
    simp_rw [map_sum,map_smul,power_read,smul_eq_mul]
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,moments]
    rw [sum_comm]
    apply sum_congr rfl;intro t _
    apply sum_congr rfl;intro s _
    ring
  rw [←E]
  by_cases I:i=j
  · subst j
    rw [←pow_two,actual_norm H Y,Matrix.diagonal_apply_eq]
    rfl
  · rw [Matrix.diagonal_apply_ne _ I,orthogonality H Y (fun K↦I (Fin.ext K))]

theorem true_hankel_det{N:ℕ}(H:1<N)(r:ℕ):
    (moments (shape N) r).det=∏i:Fin r,h (shape N) i.val:=by
  have E:=congrArg Matrix.det (actual_congruence H (y:=1) (by norm_num) r)
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,lower_det,one_mul,mul_one,Matrix.det_diagonal] at E
  exact E

/-- Tau-source conventions divide each degree-i insertion by (2y)^i
before subtracting conformal-curvature mixing. -/
def sphereGram(N r:ℕ)(y:ℝ):Matrix (Fin r) (Fin r) ℝ:=
  fun i j↦rising (shape N) (i.val+j.val)/(2*y)^(i.val+j.val)
theorem scale_gram(N r:ℕ)(y:ℝ):
    sphereGram N r y=Matrix.diagonal (fun i:Fin r↦((2*y)^i.val)⁻¹)*
      moments (shape N) r*Matrix.diagonal (fun i:Fin r↦((2*y)^i.val)⁻¹):=by
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  unfold sphereGram moments
  rw [pow_add]
  simp [div_eq_mul_inv,_root_.mul_inv_rev] <;> ring
theorem actual_source_entry{N:ℕ}(H:1<N){y:ℝ}(Y:0<y)(r:ℕ)(i j:Fin r):
    sphereGram N r y i j=raw N (i.val+j.val) y/raw N 0 y/2^(i.val+j.val):=by
  unfold sphereGram
  rw [normalized_radial H _ Y,mul_pow]
  ring
theorem sphere_det{N:ℕ}(H:1<N)(r:ℕ)(y:ℝ):
    (sphereGram N r y).det=∏i:Fin r,norm N i.val y:=by
  rw [scale_gram,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,true_hankel_det H]
  simp_rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  unfold h TTStarToda.norm
  rw [show 2*i.val=i.val+i.val by omega,pow_add]
  simp [div_eq_mul_inv,_root_.mul_inv_rev] <;> ring
theorem actual_hankel_quotient{N:ℕ}(H:1<N)(n:ℕ){y:ℝ}(Y:0<y):
    (sphereGram N (n+1) y).det/(sphereGram N n y).det=metric N n y:=by
  rw [sphere_det H,sphere_det H,Fin.prod_univ_castSucc,actual_metric H n Y]
  simp only [Fin.val_castSucc,Fin.val_last]
  rw [mul_div_cancel_left₀ _ (prod_pos (fun i _↦norm_positive H i.val Y)).ne']
#print axioms true_hankel_det
#print axioms sphere_det
#print axioms actual_hankel_quotient
end AdS5CFT4.Localization.TTStarHankel
