import AdS5CFT4.Perturbative.TimelikeAllSpinMoments
/-! Exact all-spin diagonalization of the measured real/timelike
gluon–Weyl–scalar Mellin kernel. The three genuine eigenvectors
are written with polynomial components, proved nonzero and form
a basis. Their shifted harmonic eigenvalues are extracted from
the actual nine moments, not assumed universal anomalous dimensions. -/
noncomputable section
namespace AdS5CFT4.Perturbative.TimelikeAll
open Real Matrix Finset
open AdS5CFT4.Perturbative.TwistTwo (H pos)

def eigenbasis(n:ℕ):Matrix (Fin 3) (Fin 3) ℝ:=
  let y:ℝ:=n
  !![1,-6*(y+1),(y+1)*(y+2);
     1,3,-(y+2)*(y+4);
     1,2*(y+3),(y+3)*(y+4)]

def relativeEigen(n:ℕ):Fin 3→ℝ:=
  let y:ℝ:=n
  ![0,-2/(y+1)-2/(y+2),-2/(y+1)-2/(y+2)-2/(y+3)-2/(y+4)]

def harmonicEigen(n:ℕ):Fin 3→ℝ:=![-2*H n,-2*H (n+2),-2*H (n+4)]

theorem actual_rational_modes(n:ℕ):
    shiftMatrix n*eigenbasis n=eigenbasis n*Matrix.diagonal (relativeEigen n):=by
  have A:((n:ℝ)+1)≠0:=by positivity
  have B:((n:ℝ)+2)≠0:=by positivity
  have C:((n:ℝ)+3)≠0:=by positivity
  have D:((n:ℝ)+4)≠0:=by positivity
  ext i j
  fin_cases i <;>fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_succ,shiftMatrix,baseMoment,
      eigenbasis,relativeEigen,Matrix.diagonal] <;>field_simp [A,B,C,D] <;>ring

theorem harmonic_shift(n:ℕ)(k:Fin 3):
    relativeEigen n k-2*H n=harmonicEigen n k:=by
  have A:H (n+2)=H n+1/((n:ℝ)+1)+1/((n:ℝ)+2):=by
    rw [TwistTwo.H_succ (n+1),TwistTwo.H_succ n]
    unfold pos
    push_cast
    congr 1 <;>ring
  have B:H (n+4)=H n+1/((n:ℝ)+1)+1/((n:ℝ)+2)+1/((n:ℝ)+3)+1/((n:ℝ)+4):=by
    rw [show n+4=n+3+1 by omega,TwistTwo.H_succ (n+3),show n+3=n+2+1 by omega,
      TwistTwo.H_succ (n+2),A]
    unfold pos
    push_cast
    congr 1 <;>ring
  fin_cases k <;>norm_num [relativeEigen,harmonicEigen,A,B] <;>ring

theorem actual_diagonalization(n:ℕ):
    momentMatrix n*eigenbasis n=eigenbasis n*Matrix.diagonal (harmonicEigen n):=by
  rw [actual_all_moments,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,
    actual_rational_modes]
  have E:Matrix.diagonal (harmonicEigen n)=
      Matrix.diagonal (relativeEigen n)-(2*H n) • (1:Matrix (Fin 3) (Fin 3) ℝ):=by
    ext i j
    by_cases h:i=j
    · subst j
      simp [Matrix.diagonal_apply_eq,Matrix.one_apply,harmonic_shift]
    · simp [Matrix.diagonal_apply,Matrix.one_apply,h]
  rw [E,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one]

theorem basis_det(n:ℕ):(eigenbasis n).det=
    2*(2*(n:ℝ)+3)*(2*(n:ℝ)+5)*(2*(n:ℝ)+7):=by
  rw [Matrix.det_fin_three]
  norm_num [eigenbasis]
  ring

theorem basis_nonsingular(n:ℕ):(eigenbasis n).det≠0:=by
  rw [basis_det];positivity

theorem shifted_spectrum(n:ℕ)(s:ℝ):
    (momentMatrix n-s • (1:Matrix (Fin 3) (Fin 3) ℝ)).det=
      (-2*H n-s)*(-2*H (n+2)-s)*(-2*H (n+4)-s):=by
  have E:(momentMatrix n-s • (1:Matrix (Fin 3) (Fin 3) ℝ))*eigenbasis n=
    eigenbasis n*Matrix.diagonal (fun k=>harmonicEigen n k-s):=by
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,actual_diagonalization]
    have Q:Matrix.diagonal (fun k=>harmonicEigen n k-s)=
        Matrix.diagonal (harmonicEigen n)-s • (1:Matrix (Fin 3) (Fin 3) ℝ):=by
      ext i j
      by_cases h:i=j
      · subst j;simp [Matrix.diagonal_apply,Matrix.one_apply]
      · simp [Matrix.diagonal_apply,Matrix.one_apply,h]
    rw [Q,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one]
  have H:=congrArg Matrix.det E
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal] at H
  apply mul_right_cancel₀ (basis_nonsingular n)
  rw [H,Fin.prod_univ_succ]
  simp [harmonicEigen]
  ring

theorem energy_eigenvector(n:ℕ): (momentMatrix n).mulVec (fun _=>1)=
    fun _=> -2*H n:=by
  have E:=congrArg (fun M:Matrix (Fin 3) (Fin 3) ℝ=>fun k=>M k 0) (actual_diagonalization n)
  funext i
  have F:=congrFun E i
  fin_cases i <;> simpa [Matrix.mul_apply,Matrix.mulVec,dotProduct,Matrix.diagonal_apply,
    eigenbasis,harmonicEigen,Fin.sum_univ_succ] using F

end AdS5CFT4.Perturbative.TimelikeAll
#print axioms AdS5CFT4.Perturbative.TimelikeAll.actual_diagonalization
#print axioms AdS5CFT4.Perturbative.TimelikeAll.shifted_spectrum
#print axioms AdS5CFT4.Perturbative.TimelikeAll.energy_eigenvector
