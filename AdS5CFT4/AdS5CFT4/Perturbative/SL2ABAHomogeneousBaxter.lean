import AdS5CFT4.Perturbative.SL2ABACreation
import AdS5CFT4.Perturbative.QSCHahnGaudinEvaluation
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
/-! # Actual Bethe root product as homogeneous Hahn polynomial in R,K.
The operators genuinely commute. Evaluate the actual finite monic
Baxter polynomial homogenized in two commuting operators, X₀=K,
X₁=−iR, not a formal division by the raising operator. The literal
ordered monodromy-creation product is then the same operator. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.ABA
open Complex Finset Polynomial
open AdS5CFT4.Perturbative.QSC.Hahn

def opsAlg:Subalgebra ℂ End:=Algebra.adjoin ℂ ({K,R}:Set End)
private theorem ops_commute : ({K,R}:Set End).Pairwise Commute:=by
  intro p hp q hq _
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp hq
  rcases hp with rfl|rfl <;> rcases hq with rfl|rfl
  · exact Commute.refl _
  · exact R_K_commute.symm
  · exact R_K_commute
  · exact Commute.refl _

local instance : IsMulCommutative opsAlg:=Algebra.isMulCommutative_adjoin ℂ ops_commute
local instance : CommRing opsAlg where
  __ := (inferInstance : Ring opsAlg)
  mul_comm := mul_comm'

def ks:opsAlg:=⟨K,Algebra.subset_adjoin (by simp)⟩
def rs:opsAlg:=⟨R,Algebra.subset_adjoin (by simp)⟩
def opVars(i:Fin 2):opsAlg:=if i=0 then ks else (-I) • rs
def opEval:P→ₐ[ℂ]End:=opsAlg.val.comp (MvPolynomial.aeval (R:=ℂ) opVars)

theorem opEval_X0:opEval (MvPolynomial.X 0)=K:=by simp [opEval,opVars,ks]
theorem opEval_X1:opEval (MvPolynomial.X 1)=(-I) • R:=by
  change opsAlg.val (MvPolynomial.aeval (R:=ℂ) opVars (MvPolynomial.X 1))=_
  rw [MvPolynomial.aeval_X]
  change ((opVars 1:opsAlg):End)=_
  rw [opVars,if_neg (by decide:(1:Fin 2)≠0)]
  rfl
theorem opEval_C(c:ℂ):opEval (MvPolynomial.C c)=c • (1:End):=by
  simp [opEval,Algebra.algebraMap_eq_smul_one]

def betheOp(n:ℕ):End:=opEval ((jacPolyC n).homogenize n)
def cSub(u:ℂ):opsAlg:=ks+(I*u) • rs

theorem cSub_val(u:ℂ):((cSub u):End)=COp u:=rfl

theorem actual_jacPoly_product(n:ℕ):jacPolyC n=∏i:Fin n,(X-C (rootC n i)):=by
  apply Polynomial.funext
  intro z
  simp [jacPoly_eval_mQ,mQ,eval_prod]

theorem linear_homogenize(c:ℂ):
    (X-C c:Polynomial ℂ).homogenize 1=MvPolynomial.X 0-MvPolynomial.C c*MvPolynomial.X 1:=by
  simp [Polynomial.homogenize_sub,Polynomial.homogenize_X,Polynomial.homogenize_C]

theorem betheOp_actual_root_product(n:ℕ):
    betheOp n=(List.ofFn fun i:Fin n=>COp (rootC n i)).prod:=by
  have H:(jacPolyC n).homogenize n=∏i:Fin n,(MvPolynomial.X 0-MvPolynomial.C (rootC n i)*MvPolynomial.X 1):=by
    rw [actual_jacPoly_product]
    have E:=Polynomial.homogenize_finsetProd (s:=(univ:Finset (Fin n)))
      (p:=fun i=>X-C (rootC n i)) (n:=fun _=>1) (fun i _=>by simp)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_one,linear_homogenize] at E
    exact E
  unfold betheOp
  rw [H]
  change opsAlg.val (MvPolynomial.aeval (R:=ℂ) opVars (∏i:Fin n,(MvPolynomial.X 0-MvPolynomial.C (rootC n i)*MvPolynomial.X 1:P)))=_
  rw [map_prod]
  have E:∀i:Fin n,MvPolynomial.aeval (R:=ℂ) opVars (MvPolynomial.X 0-MvPolynomial.C (rootC n i)*MvPolynomial.X 1)=
      cSub (rootC n i):=by
    intro i
    simp only [map_sub,map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_C,opVars,if_true,
      show (1:Fin 2)≠0 by decide,if_false,cSub]
    rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,smul_smul,sub_eq_add_neg,←neg_smul]
    congr 1
    ring
  simp_rw [E]
  rw [←List.prod_ofFn,map_list_prod,List.map_ofFn]
  congr 1

theorem betheOp_zero:betheOp 0=1:=by
  rw [betheOp_actual_root_product]
  simp

theorem actual_jacPoly_recurrence(n:ℕ):
    jacPolyC (n+2)=X*jacPolyC (n+1)-C (jacBeta n:ℂ)*jacPolyC n:=by
  simp [jacPolyC,realHahn]

theorem jacHom_recurrence(n:ℕ):
    (jacPolyC (n+2)).homogenize (n+2)=
      MvPolynomial.X 0*(jacPolyC (n+1)).homogenize (n+1)-
        MvPolynomial.C (jacBeta n:ℂ)*((MvPolynomial.X 1)^2*(jacPolyC n).homogenize n):=by
  rw [actual_jacPoly_recurrence,Polynomial.homogenize_sub,Polynomial.homogenize_C_mul]
  have E:=Polynomial.homogenize_mul (X:Polynomial ℂ) (jacPolyC (n+1))
    (m:=1) (n:=n+1) (by simp) (by rw [jacPolyC_degree])
  rw [show 1+(n+1)=n+2 by omega,Polynomial.homogenize_X (by decide:1≠0)] at E
  simp at E
  rw [E]
  have F:=Polynomial.homogenize_mul (1:Polynomial ℂ) (jacPolyC n)
    (m:=2) (n:=n) (by simp) (by rw [jacPolyC_degree])
  have F0:(jacPolyC n).homogenize (n+2)=(MvPolynomial.X 1)^2*(jacPolyC n).homogenize n:=by
    simpa [show 2+n=n+2 by omega] using F
  rw [F0]

private theorem negFactor {T:Type*}[Ring T][Algebra ℂ T](a:ℂ)(x y z:T):
    x-a • ((-y)*z)=x+a • (y*z):=by rw [neg_mul,smul_neg,sub_neg_eq_add]

theorem betheOp_recurrence(n:ℕ):
    betheOp (n+2)=K*betheOp (n+1)+(jacBeta n:ℂ) • (R^2*betheOp n):=by
  unfold betheOp
  rw [jacHom_recurrence]
  simp only [map_mul,map_sub,map_pow,opEval_X0,opEval_X1,opEval_C]
  rw [smul_pow,show (-I:ℂ)^2= -1 by rw [neg_sq,I_sq]]
  simp only [neg_one_smul,smul_mul_assoc,one_mul]
  exact negFactor (jacBeta n:ℂ) _ (R^2) _
end AdS5CFT4.Perturbative.SL2.ABA
#print axioms AdS5CFT4.Perturbative.SL2.ABA.betheOp_actual_root_product
#print axioms AdS5CFT4.Perturbative.SL2.ABA.betheOp_recurrence
