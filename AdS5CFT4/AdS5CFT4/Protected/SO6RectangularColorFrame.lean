import AdS5CFT4.Protected.SO6RectangularMeasuredGram
import AdS5CFT4.Protected.SO6SingletCenterSource
import AdS5CFT4.Perturbative.QuarticAdjointBasis
/-! The abstract rectangular Gaussian coordinates are those of
the original six real adjoints in an actual traceless trace basis.
The conventional half-normalized T_a basis is rescaled by sqrt(2)
to unit trace metric. The basis assumptions are stated explicitly. -/
noncomputable section
namespace AdS5CFT4.Protected.RectangularGram
open Matrix Finset MvPolynomial
open AdS5CFT4.Perturbative.QuarticAdjoint
open AdS5CFT4.Perturbative.AdjointBox
open scoped Classical ComplexConjugate
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]
abbrev R(ι:Type*):=P (Fin 6) ι

lemma normalized_pair (B:TraceBasis N ι)(a b:ι):
 (((Real.sqrt 2:ℝ):ℂ) • B.T a * (((Real.sqrt 2:ℝ):ℂ) • B.T b)).trace=
 if a=b then 1 else 0:=by
 rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul,B.orthogonal]
 have H:((Real.sqrt 2:ℝ):ℂ)*((Real.sqrt 2:ℝ):ℂ)=2:=by
  exact_mod_cast Real.mul_self_sqrt (by norm_num:0≤(2:ℝ))
 simp only [smul_eq_mul,←mul_assoc,H]
 split_ifs <;>norm_num

def gmat(B:TraceBasis N ι)(a:ι):Matrix (Fin N) (Fin N) (R ι):=
 (MvPolynomial.C:ℂ→+*R ι).mapMatrix (((Real.sqrt 2:ℝ):ℂ) • B.T a)
def phi(B:TraceBasis N ι)(s:Fin 6):Matrix (Fin N) (Fin N) (R ι):=
 ∑a:ι,x s a • gmat B a

lemma gmat_pair(B:TraceBasis N ι)(a b:ι):
 (gmat B a*gmat B b).trace=if a=b then 1 else 0:=by
 unfold gmat
 rw [←map_mul]
 change (((((Real.sqrt 2:ℝ):ℂ) • B.T a)*(((Real.sqrt 2:ℝ):ℂ) • B.T b)).map MvPolynomial.C).trace=_
 rw [←AddMonoidHom.map_trace,normalized_pair]
 split_ifs <;>simp

theorem original_phi_pair(B:TraceBasis N ι)(s t:Fin 6):
 (phi B s*phi B t).trace=T s t:=by
 unfold phi T
 simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum,Matrix.smul_mul,Matrix.mul_smul,
  Matrix.trace_smul,smul_eq_mul,gmat_pair,mul_ite,mul_zero,mul_one]
 apply sum_congr rfl
 intro a _
 rw [sum_eq_single a]
 · simp;ring
 · intro b _ hb;simp [Ne.symm hb,hb]
 · simp

def polynomialFrame(B:TraceBasis N ι):SixSinglet.P (Fin N)→ₐ[ℂ]R ι:=
 aeval (fun e=>phi B e.1 e.2.1 e.2.2)

lemma frame_field(B:TraceBasis N ι)(s:Fin 6):
 (polynomialFrame B).toRingHom.mapMatrix (AdS5CFT4.Perturbative.SO6.Gauss.field s)=phi B s:=by
 apply Matrix.ext
 intro i j
 change aeval _ (X (s,i,j))=_
 rw [aeval_X]

theorem frame_pair(B:TraceBasis N ι)(s t:Fin 6):
 polynomialFrame B (SixSinglet.T s t)=T s t:=by
 unfold SixSinglet.T AdS5CFT4.Perturbative.SO6.Gauss.tr AdS5CFT4.Perturbative.SO6.Gauss.word
 simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
 rw [AddMonoidHom.map_trace]
 change ((polynomialFrame B).toRingHom.mapMatrix (_*_)).trace=_
 rw [map_mul,frame_field,frame_field,original_phi_pair]

theorem frame_C(B:TraceBasis N ι):polynomialFrame B SixSinglet.C2=C4:=by
 simp [SixSinglet.C2,SixSinglet.K,C4,K,map_sum,map_mul,frame_pair]

theorem frame_E(B:TraceBasis N ι):polynomialFrame B SixSinglet.E2=E4:=by
 simp [SixSinglet.E2,E4,map_sum,map_mul,frame_pair]

#print axioms frame_C
#print axioms frame_E
end AdS5CFT4.Protected.RectangularGram
