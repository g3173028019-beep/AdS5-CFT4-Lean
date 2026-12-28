import AdS5CFT4.Protected.FtermAmbientSpectralGap
import Mathlib.LinearAlgebra.Matrix.Hermitian
noncomputable section
namespace AdS5CFT4.Protected.FtermBound
open Finset MvPolynomial Matrix Gaussian
open AdS5CFT4.Perturbative.HolomorphicFterm
open AdS5CFT4.Perturbative.BargmannTransport (inner_conj)
open scoped Classical ComplexConjugate
variable {F ι:Type*} [Fintype F] [LinearOrder F] [Fintype ι] [DecidableEq ι]
lemma mono_left_read(d:Coord F ι→₀ℕ)(P:Poly F ι):Gaussian.inner (monomial d 1) P=P.coeff d*(Gaussian.multiplicity d:ℂ):=by
 rw [Gaussian.inner_coeff,MvPolynomial.support_monomial,if_neg one_ne_zero,Finset.sum_singleton];simp
lemma mono_right_read(d:Coord F ι→₀ℕ)(P:Poly F ι):Gaussian.inner P (monomial d 1)=conj (P.coeff d)*(Gaussian.multiplicity d:ℂ):=by
 rw [←inner_conj (monomial d 1) P,mono_left_read,map_mul,map_natCast]
/-- The true integer-coordinate rows are symmetric after the measured factorial weights. -/
theorem actual_weighted_row_sym(d e:Coord F ι→₀ℕ):
 (Gaussian.multiplicity d:ℝ)*(entryI d e:ℝ)=(Gaussian.multiplicity e:ℝ)*(entryI e d:ℝ):=by
 have E:=actual_hermitian (monomial e (1:ℂ)) (monomial d 1)
 rw [mono_right_read,mono_left_read,actual_integer_entry,actual_integer_entry,map_intCast] at E
 have R:=congrArg Complex.re E
 simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,Complex.intCast_re,Complex.intCast_im,mul_zero,zero_mul,sub_zero] at R
 linarith
lemma multiplicity_positive(d:Coord F ι→₀ℕ):0<(Gaussian.multiplicity d:ℝ):=by
 have E:0<Gaussian.multiplicity d:=by unfold Gaussian.multiplicity;exact prod_pos (fun a _=>Nat.factorial_pos _)
 exact_mod_cast E
def sqWeight(d:Coord F ι→₀ℕ):ℝ:=Real.sqrt (Gaussian.multiplicity d:ℝ)
lemma sqWeight_pos(d:Coord F ι→₀ℕ):0<sqWeight d:=Real.sqrt_pos.2 (multiplicity_positive d)
lemma sqWeight_sq(d:Coord F ι→₀ℕ):sqWeight d^2=(Gaussian.multiplicity d:ℝ):=Real.sq_sqrt (multiplicity_positive d).le
def symEntry(d e:Coord F ι→₀ℕ):ℝ:=sqWeight d*(entryI d e:ℝ)/sqWeight e
lemma symEntry_sym(d e:Coord F ι→₀ℕ):symEntry d e=symEntry e d:=by
 unfold symEntry
 apply (div_eq_div_iff (sqWeight_pos e).ne' (sqWeight_pos d).ne').2
 calc
  _=sqWeight d^2*(entryI d e:ℝ):=by ring
  _=(Gaussian.multiplicity d:ℝ)*(entryI d e:ℝ):=by rw [sqWeight_sq]
  _=(Gaussian.multiplicity e:ℝ)*(entryI e d:ℝ):=actual_weighted_row_sym d e
  _=_:=by rw [←sqWeight_sq];ring
def symMat(l:ℕ):Matrix (AmbientLabel F ι l) (AmbientLabel F ι l) ℂ:=fun d e=>(symEntry d.val e.val:ℂ)
def factorialScaler(l:ℕ):Matrix (AmbientLabel F ι l) (AmbientLabel F ι l) ℂ:=diagonal (fun d=>(sqWeight d.val:ℂ))
theorem actual_ambient_Hermitian(l:ℕ):(symMat (F:=F) (ι:=ι) l).IsHermitian:=by
 apply Matrix.IsHermitian.ext;intro d e
 change star ((symEntry e.val d.val:ℝ):ℂ)=(symEntry d.val e.val:ℂ)
 rw [Complex.star_def,Complex.conj_ofReal,symEntry_sym e.val d.val]
theorem actual_factorial_similarity(l:ℕ):
 symMat (F:=F) (ι:=ι) l*factorialScaler l=factorialScaler l*(ambientIntMatrix l).map (Int.castRingHom ℂ):=by
 ext d e
 simp only [factorialScaler,Matrix.mul_diagonal,Matrix.diagonal_mul,symMat,symEntry,ambientIntMatrix,Matrix.map_apply]
 have E:(sqWeight e.val:ℂ)≠0:=by exact_mod_cast (sqWeight_pos e.val).ne'
 change ((sqWeight d.val*(entryI d.val e.val:ℝ)/sqWeight e.val:ℝ):ℂ)*(sqWeight e.val:ℂ)=(sqWeight d.val:ℂ)*(entryI d.val e.val:ℂ)
 push_cast
 field_simp [E] <;>ring
lemma actual_scaler_det(l:ℕ):(factorialScaler (F:=F) (ι:=ι) l).det≠0:=by
 rw [factorialScaler,Matrix.det_diagonal]
 exact Finset.prod_ne_zero_iff.mpr (fun d _=>by exact_mod_cast (sqWeight_pos d.val).ne')
theorem actual_similarity_charpoly(l:ℕ):(symMat (F:=F) (ι:=ι) l).charpoly=((ambientIntMatrix (F:=F) (ι:=ι) l).map (Int.castRingHom ℂ)).charpoly:=
 Matrix.charpoly_eq_of_mul_eq_mul (actual_scaler_det (F:=F) (ι:=ι) l) (actual_factorial_similarity (F:=F) (ι:=ι) l)
#print axioms mono_left_read
#print axioms actual_weighted_row_sym
#print axioms actual_ambient_Hermitian
#print axioms actual_similarity_charpoly
end AdS5CFT4.Protected.FtermBound
