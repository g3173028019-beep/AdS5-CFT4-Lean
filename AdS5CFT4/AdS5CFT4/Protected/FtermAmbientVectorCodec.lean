import AdS5CFT4.Protected.FtermAmbientFactorialMetric
import AdS5CFT4.Perturbative.HolomorphicFtermDegree
noncomputable section
namespace AdS5CFT4.Protected.FtermBound
open Finset MvPolynomial Matrix
open AdS5CFT4.Perturbative.HolomorphicFterm
open scoped Classical
variable {F ι:Type*} [Fintype F] [LinearOrder F] [Fintype ι] [DecidableEq ι]
def vectorPoly{l:ℕ}(c:AmbientLabel F ι l→ℂ):Poly F ι:=∑e:AmbientLabel F ι l,monomial e.val (c e)
lemma vectorPoly_hom{l:ℕ}(c:AmbientLabel F ι l→ℂ):(vectorPoly c).IsHomogeneous l:=by
 unfold vectorPoly;apply IsHomogeneous.sum;intro e _;exact isHomogeneous_monomial _ e.property
theorem actual_vectorPoly_read{l:ℕ}(c:AmbientLabel F ι l→ℂ):ambientVector (l:=l) (vectorPoly c)=c:=by
 funext d
 unfold ambientVector vectorPoly
 simp only [coeff_sum,coeff_monomial]
 have E(e:AmbientLabel F ι l):(if d.val=e.val then c e else 0)=(if e=d then c d else 0):=by
  by_cases h:e=d
  · subst e;simp
  · have K:d.val≠e.val:=fun E=>h (Subtype.ext E.symm)
    simp [K,h]
 simp_rw [E];simp
lemma actual_ambient_vector_inj{l:ℕ}(P Q:Poly F ι)(HP:P.IsHomogeneous l)(HQ:Q.IsHomogeneous l)
 (E:ambientVector (l:=l) P=ambientVector (l:=l) Q):P=Q:=by
 calc
  P=∑e:AmbientLabel F ι l,monomial e.val (P.coeff e.val):=actual_ambient_expansion P HP
  _=∑e:AmbientLabel F ι l,monomial e.val (Q.coeff e.val):=by
   apply sum_congr rfl;intro e _;rw [show P.coeff e.val=Q.coeff e.val from congrFun E e]
  _=Q:=(actual_ambient_expansion Q HQ).symm
lemma vectorPoly_nonzero{l:ℕ}(c:AmbientLabel F ι l→ℂ)(c0:c≠0):vectorPoly c≠0:=by
 intro E;apply c0;rw [←actual_vectorPoly_read c,E];funext d;simp [ambientVector]
lemma actual_vector_C_mul{l:ℕ}(P:Poly F ι)(γ:ℂ):ambientVector (l:=l) (C γ*P)=γ•ambientVector (l:=l) P:=by
 funext d;simp [ambientVector,coeff_C_mul]
/-- Exact physical eigenfunction from any coordinate eigenvector, using true original H. -/
theorem actual_vector_eigen{l:ℕ}(c:AmbientLabel F ι l→ℂ)(c0:c≠0)(γ:ℂ)
 (E:((ambientIntMatrix (F:=F) (ι:=ι) l).map (Int.castRingHom ℂ))*ᵥc=γ•c):
 ∃P:Poly F ι,P.IsHomogeneous l∧P≠0∧H P=C γ*P:=by
 let P:=vectorPoly c
 have HP:P.IsHomogeneous l:=vectorPoly_hom c
 refine ⟨P,HP,vectorPoly_nonzero c c0,?_⟩
 apply actual_ambient_vector_inj (H P) (C γ*P) (H_hom P HP) (HP.C_mul γ)
 rw [←actual_ambient_integer_matrix P HP,actual_vector_C_mul,show ambientVector (l:=l) P=c from actual_vectorPoly_read c,E]
lemma scaler_vec{l:ℕ}(c:AmbientLabel F ι l→ℂ)(d:AmbientLabel F ι l):
 (factorialScaler l*ᵥc) d=(sqWeight d.val:ℂ)*c d:=by rw [factorialScaler,mulVec_diagonal]
lemma scaler_vec_inj(l:ℕ):Function.Injective (fun c:AmbientLabel F ι l→ℂ=>factorialScaler l*ᵥc):=by
 intro c b E;funext d
 have A:=congrFun E d
 change (factorialScaler l*ᵥc) d=(factorialScaler l*ᵥb) d at A
 rw [scaler_vec,scaler_vec] at A
 exact mul_left_cancel₀ (show (sqWeight d.val:ℂ)≠0 by exact_mod_cast (sqWeight_pos d.val).ne') A
#print axioms actual_vectorPoly_read
#print axioms actual_vector_eigen
#print axioms scaler_vec_inj
end AdS5CFT4.Protected.FtermBound
