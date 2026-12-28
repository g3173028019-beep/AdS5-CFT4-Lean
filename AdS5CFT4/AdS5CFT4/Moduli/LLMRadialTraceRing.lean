import AdS5CFT4.Moduli.LLMRadialMatrixCalculus
import AdS5CFT4.Moduli.LLMRadialCartanCalculus
/-! General trace polynomials, including arbitrary multitraces and
finite-N relations. A common representative is used only to construct
both sides; no freeness of the traces is required. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Radial
open Matrix MvPolynomial Finset Edge
open AdS4CFT3.D4FluxActualSchurQuotient (sea)
open AdS4CFT3.D4FluxActualEigenvalueDiagonalFactors (P)
open AdS5CFT4.Protected.TraceSplit (tr lap)
open scoped BigOperators
abbrev Letters:=MvPolynomial ℕ ℂ
def M(N:ℕ):Letters→ₐ[ℂ]AdS5CFT4.Protected.TraceSplit.P N:=aeval (tr N)
def E(N:ℕ):Letters→ₐ[ℂ]P N:=aeval (monomialTrace N)
def letterShift(k:ℕ):ℕ→Letters
  | 0 => 0
  | n+1 => (n+1:ℕ) • X (k+n)
def J(k:ℕ):Derivation ℂ Letters Letters:=mkDerivation ℂ (letterShift k)
theorem natural {B:Type*} [CommRing B] [Algebra ℂ B] (r:ℕ→B)(V:B→B)(k:ℕ)
    (c:∀z:ℂ,V (algebraMap ℂ B z)=0)(s:∀f g,V (f+g)=V f+V g)
    (p:∀f g,V (f*g)=V f*g+f*V g)(x:∀n,V (r n)=aeval r (letterShift k n))(Q:Letters):
    V (aeval r Q)=aeval r (J k Q):=by
  induction Q using MvPolynomial.induction_on with
  | C z=>simp [c,J,derivation_C]
  | add f g hf hg=>rw [map_add,s,hf,hg,map_add,map_add]
  | mul_X f n hf=>
    simp only [map_mul,aeval_X,p,hf,x,Derivation.leibniz,smul_eq_mul,map_add]
    simp [J,mkDerivation_X];ring
theorem matrix_direction(N k:ℕ)(Q:Letters):direction k (M N Q)=M N (J k Q):=by
  apply natural _ _ _ (dir_constant k) (dir_add k) (dir_mul k)
  intro n;cases n with
  | zero=>simp [letterShift,dir_trace_zero]
  | succ j=>simp [letterShift,dir_trace]
theorem cartan_direction(N k:ℕ)(Q:Letters):v k (E N Q)=E N (J k Q):=by
  apply natural _ _ _ (v_constant k) (v_add k) (v_product k)
  intro n;cases n with
  | zero=>simp [letterShift,v_trace_zero]
  | succ j=>simp [letterShift,v_trace]
def cutWord(k:ℕ):Letters:=(k+1:ℕ) • ∑j∈range k,X j*X (k-1-j)
theorem matrix_cut(N k:ℕ):lap (tr N (k+1))=M N (cutWord k):=by
  rw [cut_trace];simp [M,cutWord]
theorem cartan_cut(N k:ℕ):
    E N (cutWord k)=(k+1:ℕ) • ∑j∈range k,monomialTrace N j*monomialTrace N (k-1-j):=by simp [E,cutWord]
#print axioms matrix_direction
#print axioms cartan_direction
end AdS5CFT4.Moduli.LLM.Radial
