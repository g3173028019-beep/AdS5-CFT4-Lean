import AdS5CFT4.SUSY.SixImpurityPhysicalState
import AdS5CFT4.SUSY.SixImpurityD4Polynomial
/-! Bind the published (4.4) commutator operators to the
actual selected projected trace polynomials. The change of
basis is independently derived from the literal cyclic matrix
trace, not selected by fitting the spectral polynomial. -/
noncomputable section
namespace AdS5CFT4.SUSY.SixImpurity
open Matrix MvPolynomial
open AdS5CFT4.Perturbative (Pol obs word letter obs_rotate)
open AdS5CFT4.Perturbative.SixMix (U V W A B D E Z2)
open AdS5CFT4.SUSY.SL2Finite (Poly Mat S br)
open scoped BigOperators

lemma expand1 {R:Type*}[Ring R](X Z:R):
    (X*Z-Z*X)*(X*Z-Z*X)*Z*Z=
      X*Z*X*Z*Z*Z-X*Z*Z*X*Z*Z-Z*X*X*Z*Z*Z+Z*X*Z*X*Z*Z:=by noncomm_ring
lemma expand2 {R:Type*}[Ring R](X Z:R):
    (X*Z-Z*X)*Z*(X*Z-Z*X)*Z=
      X*Z*Z*X*Z*Z-X*Z*Z*Z*X*Z-Z*X*Z*X*Z*Z+Z*X*Z*Z*X*Z:=by noncomm_ring
lemma expand3 {R:Type*}[Ring R](X Z:R):
    (X*Z-Z*X)*(X*Z-Z*X)=X*Z*X*Z-X*Z*Z*X-Z*X*X*Z+Z*X*Z*X:=by noncomm_ring

variable {ι : Type*}[Fintype ι][DecidableEq ι]
lemma trace_word_obs (w:List Bool):trace (word w:Matrix ι ι (Pol ι ℂ))=obs w:=rfl
def rawO1:Pol ι ℂ:=trace (AdS5CFT4.Perturbative.comm (letter false) (letter true) * AdS5CFT4.Perturbative.comm (letter false) (letter true)*letter true*letter true)
def rawO2:Pol ι ℂ:=trace (AdS5CFT4.Perturbative.comm (letter false) (letter true)*letter true*AdS5CFT4.Perturbative.comm (letter false) (letter true)*letter true)
def rawO3:Pol ι ℂ:=trace (letter true*letter true)*trace (AdS5CFT4.Perturbative.comm (letter false) (letter true)*AdS5CFT4.Perturbative.comm (letter false) (letter true))

lemma raw1_read : (rawO1:Pol ι ℂ)= -U+V:=by
  unfold rawO1
  rw [show (AdS5CFT4.Perturbative.comm (letter false) (letter true)*AdS5CFT4.Perturbative.comm (letter false) (letter true)*letter true*letter true:
      Matrix ι ι (Pol ι ℂ))=word [false,true,false,true,true,true]-word [false,true,true,false,true,true]-
        word [true,false,false,true,true,true]+word [true,false,true,false,true,true] by
    simp only [word,Matrix.mul_one,AdS5CFT4.Perturbative.comm];
    simpa only [mul_assoc] using expand1 (letter false:Matrix ι ι (Pol ι ℂ)) (letter true)]
  simp only [Matrix.trace_add,Matrix.trace_sub,trace_word_obs]
  rw [show (obs [true,false,false,true,true,true]:Pol ι ℂ)=A from obs_rotate [true] [false,false,true,true,true],
      show (obs [true,false,true,false,true,true]:Pol ι ℂ)=B from obs_rotate [true] [false,true,false,true,true]]
  change B-AdS5CFT4.Perturbative.SixMix.C-A+B=-(A-B)+(B-AdS5CFT4.Perturbative.SixMix.C)
  ring
lemma raw2_read : (rawO2:Pol ι ℂ)= -2*V:=by
  unfold rawO2
  rw [show (AdS5CFT4.Perturbative.comm (letter false) (letter true)*letter true*AdS5CFT4.Perturbative.comm (letter false) (letter true)*letter true:
      Matrix ι ι (Pol ι ℂ))=word [false,true,true,false,true,true]-word [false,true,true,true,false,true]-
        word [true,false,true,false,true,true]+word [true,false,true,true,false,true] by
    simp only [word,Matrix.mul_one,AdS5CFT4.Perturbative.comm];
    simpa only [mul_assoc] using expand2 (letter false:Matrix ι ι (Pol ι ℂ)) (letter true)]
  simp only [Matrix.trace_add,Matrix.trace_sub,trace_word_obs]
  rw [show (obs [false,true,true,true,false,true]:Pol ι ℂ)=B from obs_rotate [false,true,true,true] [false,true],
      show (obs [true,false,true,false,true,true]:Pol ι ℂ)=B from obs_rotate [true] [false,true,false,true,true],
      show (obs [true,false,true,true,false,true]:Pol ι ℂ)=AdS5CFT4.Perturbative.SixMix.C from obs_rotate [true] [false,true,true,false,true]]
  change AdS5CFT4.Perturbative.SixMix.C-B-B+AdS5CFT4.Perturbative.SixMix.C= -2*(B-AdS5CFT4.Perturbative.SixMix.C)
  ring
lemma raw3_read : (rawO3:Pol ι ℂ)= -2*W:=by
  unfold rawO3
  rw [show (letter true*letter true:Matrix ι ι (Pol ι ℂ))=word [true,true] by simp [word],
      show (AdS5CFT4.Perturbative.comm (letter false) (letter true)*AdS5CFT4.Perturbative.comm (letter false) (letter true):Matrix ι ι (Pol ι ℂ))=
        word [false,true,false,true]-word [false,true,true,false]-word [true,false,false,true]+word [true,false,true,false] by
      simp only [word,Matrix.mul_one,AdS5CFT4.Perturbative.comm]
      simpa only [mul_assoc] using expand3 (letter false:Matrix ι ι (Pol ι ℂ)) (letter true)]
  simp only [Matrix.trace_add,Matrix.trace_sub,trace_word_obs]
  rw [show (obs [false,true,true,false]:Pol ι ℂ)=AdS5CFT4.Perturbative.blockFour from obs_rotate [false,true,true] [false],
      show (obs [true,false,false,true]:Pol ι ℂ)=AdS5CFT4.Perturbative.blockFour from obs_rotate [true] [false,false,true],
      show (obs [true,false,true,false]:Pol ι ℂ)=AdS5CFT4.Perturbative.alternatingFour from obs_rotate [true] [false,true,false]]
  change Z2*(AdS5CFT4.Perturbative.alternatingFour-AdS5CFT4.Perturbative.blockFour-
    AdS5CFT4.Perturbative.blockFour+AdS5CFT4.Perturbative.alternatingFour)= -2*(D-E)
  unfold D E
  ring

def o1 (N:ℕ):Poly 2 N:=suEval N rawO1
def o2 (N:ℕ):Poly 2 N:=suEval N rawO2
def o3 (N:ℕ):Poly 2 N:=suEval N rawO3
def sourceState (N:ℕ)(v:Fin 3→ℂ):Poly 2 N:=
  C (v 0)*o1 N+C (v 1)*o2 N+C (v 2)*o3 N

lemma su_mul {N:ℕ}(A B:Matrix (Fin N) (Fin N) (Pol (Fin N) ℂ)):
    (A*B).map (suEval N)=A.map (suEval N)*B.map (suEval N):=
  Matrix.map_mul (f:=suEval N)
lemma su_sub {N:ℕ}(A B:Matrix (Fin N) (Fin N) (Pol (Fin N) ℂ)):
    (A-B).map (suEval N)=A.map (suEval N)-B.map (suEval N):=by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply,Matrix.sub_apply,map_sub]
lemma physical_o1 (N:ℕ):
    o1 N=trace (br (S (N:=N) 0) (S 1)*br (S 0) (S 1)*S 1*S 1):=by
  unfold o1 rawO1 AdS5CFT4.Perturbative.comm br
  rw [AddMonoidHom.map_trace]
  simp only [su_mul,su_sub,su_letter,flavor]
  rfl
lemma physical_o2 (N:ℕ):
    o2 N=trace (br (S (N:=N) 0) (S 1)*S 1*br (S 0) (S 1)*S 1):=by
  unfold o2 rawO2 AdS5CFT4.Perturbative.comm br
  rw [AddMonoidHom.map_trace]
  simp only [su_mul,su_sub,su_letter,flavor]
  rfl
lemma physical_o3 (N:ℕ):
    o3 N=trace (S (N:=N) 1*S 1)*trace (br (S 0) (S 1)*br (S 0) (S 1)):=by
  unfold o3 rawO3 AdS5CFT4.Perturbative.comm br
  rw [map_mul,AddMonoidHom.map_trace,AddMonoidHom.map_trace]
  simp only [su_mul,su_sub,su_letter,flavor]
  rfl
theorem source_state_read (N:ℕ)(v:Fin 3→ℂ):
    sourceState N v=actualState N (basisChange*ᵥ v):=by
  unfold sourceState o1 o2 o3 actualState AdS5CFT4.Perturbative.SixMix.state
  rw [raw1_read,raw2_read,raw3_read]
  simp [basisChange,Matrix.mulVec,dotProduct,Fin.sum_univ_three,suEval_C,map_ofNat]
  ring
#print axioms physical_o1
#print axioms physical_o2
#print axioms physical_o3
#print axioms source_state_read
end AdS5CFT4.SUSY.SixImpurity
