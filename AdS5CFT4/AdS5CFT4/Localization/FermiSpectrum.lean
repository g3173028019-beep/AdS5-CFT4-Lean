import AdS5CFT4.Localization.WilsonLeakage
import Mathlib.Analysis.Matrix.Spectrum

/-! # Hermitian Fermi compression, not a determinant ansatz
Changing from monic to orthonormal Hermites conjugates the measured
orbital matrix by its true norm diagonal. Rotate the Hermite waves into
its real orthonormal eigenbasis. Every spectral probability below is
constructed from the actual squared Gaussian wavefunction. -/
open Real Filter Set Finset MeasureTheory Matrix
open scoped Topology BigOperators Matrix
noncomputable section
namespace AdS5CFT4.Localization.FermiSpectrum
open WilsonMultiplicative ExteriorWilson HermiteKernel

def d (n : ℕ) := sqrt (n.factorial:ℝ)
theorem d_pos (n : ℕ) : 0<d n := sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos n)
theorem d_sq (n : ℕ) : d n^2=(n.factorial:ℝ) := sq_sqrt (Nat.cast_nonneg _)
def D (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal (fun i ↦ d i)

def herm (N : ℕ) (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j ↦ hermiteGram i j t/(d i*d j)

theorem hermitian (N : ℕ) (t : ℝ) : (herm N t).IsHermitian := by
  ext i j;change hermiteGram j i t/(d j*d i)=hermiteGram i j t/(d i*d j)
  rw [hermiteGram_comm,mul_comm (d j)]

def U (N : ℕ) (t : ℝ) : Matrix (Fin N) (Fin N) ℝ := (hermitian N t).eigenvectorUnitary
def eig (N : ℕ) (t : ℝ) : Fin N → ℝ := (hermitian N t).eigenvalues

theorem left_unit (N : ℕ) (t : ℝ) : (U N t)ᵀ*U N t=1 := by
  simpa only [U,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_star_mul_self (hermitian N t).eigenvectorUnitary

theorem right_unit (N : ℕ) (t : ℝ) : U N t*(U N t)ᵀ=1 := by
  have h := Unitary.coe_mul_star_self (hermitian N t).eigenvectorUnitary
  change U N t * star (U N t) = 1 at h
  simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using h

theorem eigenbasis (N : ℕ) (t : ℝ) : (U N t)ᵀ*herm N t*U N t=Matrix.diagonal (eig N t) := by
  have e := (hermitian N t).conjStarAlgAut_star_eigenvectorUnitary
  simpa only [U,eig,Unitary.conjStarAlgAut_star_apply,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial,RCLike.ofReal_real_eq_id,Function.id_comp] using e

theorem diagonalize (N : ℕ) (t : ℝ) : herm N t*U N t=U N t*Matrix.diagonal (eig N t) := by
  rw [←eigenbasis,←Matrix.mul_assoc,←Matrix.mul_assoc,right_unit,Matrix.one_mul]

theorem exchange_basis (N : ℕ) (t : ℝ) : D N*occupied N t=herm N t*D N := by
  ext i j
  rw [D,Matrix.diagonal_mul,Matrix.mul_diagonal,occupied_apply,←d_sq]
  change d i*(hermiteGram i j t/d i^2)=hermiteGram i j t/(d i*d j)*d j
  field_simp [(d_pos _).ne']

private theorem detD (N : ℕ) : (D N).det≠0 := by
  rw [D,Matrix.det_diagonal];exact (prod_pos (fun i _ ↦ d_pos _)).ne'

theorem det_fugacity (N : ℕ) (t y : ℝ) :
    (1+y • occupied N t).det=∏ j : Fin N,(1+y*eig N t j) := by
  have C : D N*(1+y • occupied N t)=(1+y • herm N t)*D N := by
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_smul,Matrix.smul_mul,exchange_basis]
  have E : (1+y • herm N t)*U N t=U N t*(1+y • Matrix.diagonal (eig N t)) := by
    rw [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,diagonalize]
  have V : (U N t).det≠0 := by
    have h := congrArg Matrix.det (left_unit N t)
    rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at h
    intro z;rw [z,zero_mul] at h;norm_num at h
  have c := congrArg Matrix.det C
  have e := congrArg Matrix.det E
  simp only [Matrix.det_mul] at c e
  rw [mul_comm _ (D N).det] at c
  rw [mul_comm (U N t).det] at e
  rw [mul_left_cancel₀ (detD N) c,mul_right_cancel₀ V e]
  have diag : (1+y • Matrix.diagonal (eig N t))=Matrix.diagonal (fun j ↦ 1+y*eig N t j) := by
    ext i j;by_cases eq : i=j <;> simp [Matrix.one_apply,Matrix.diagonal_apply,eq]
  rw [diag,Matrix.det_diagonal]

def wave (i : ℕ) (x : ℝ) := hfun i x/d i
def rotate (N : ℕ) (t : ℝ) (j : Fin N) (x : ℝ) :=
  ∑ i,U N t i j*wave i x

theorem measured_wave (i j : ℕ) (s : ℝ) :
    Integrable (fun x ↦ wave i x*wave j x*exp (s*x)) stdGaussian ∧
    (∫ x,wave i x*wave j x*exp (s*x) ∂stdGaussian)=hermiteGram i j s/(d i*d j) := by
  have e (x : ℝ) : wave i x*wave j x*exp (s*x)=hfun i x*hfun j x*exp (s*x)/(d i*d j) := by unfold wave;ring
  simp_rw [e]
  constructor
  · simpa only [hfun,Polynomial.eval_mul] using
      (integrable_gaussianPoly (hermiteR i*hermiteR j) s).div_const (d i*d j)
  · rw [integral_div];simp [hermiteGram,gaussianPoly,hfun]

theorem rotated_source (N : ℕ) (t s : ℝ) (j : Fin N) :
    Integrable (fun x ↦ (rotate N t j x)^2*exp (s*x)) stdGaussian ∧
    (∫ x,(rotate N t j x)^2*exp (s*x) ∂stdGaussian)=((U N t)ᵀ*herm N s*U N t) j j := by
  let term := fun (k i : Fin N) (x : ℝ) ↦
    (U N t i j*U N t k j)*(wave i x*wave k x*exp (s*x))
  have it (k i : Fin N) : Integrable (term k i) stdGaussian := (measured_wave i k s).1.const_mul _
  have e (x : ℝ) : (rotate N t j x)^2*exp (s*x)=∑ k,∑ i,term k i x := by
    simp [rotate,pow_two,Finset.sum_mul,Finset.mul_sum,term,mul_comm,mul_left_comm,mul_assoc]
  simp_rw [e]
  constructor
  · exact integrable_finsetSum _ (fun _ _ ↦ integrable_finsetSum _ (fun _ _ ↦ it ..))
  · rw [integral_finsetSum _ (fun k _ ↦ integrable_finsetSum _ (fun i _ ↦ it k i))]
    simp only [integral_finsetSum _ (fun _ _ ↦ it ..),term,integral_const_mul,(measured_wave ..).2,
      Matrix.mul_apply,Matrix.transpose_apply,herm,Finset.sum_mul]
    apply sum_congr rfl;intro k _;apply sum_congr rfl;intro i _;ring

#print axioms det_fugacity
#print axioms rotated_source
end AdS5CFT4.Localization.FermiSpectrum
