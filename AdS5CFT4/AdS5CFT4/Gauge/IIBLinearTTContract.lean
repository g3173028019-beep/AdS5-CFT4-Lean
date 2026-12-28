import AdS5CFT4.Gauge.IIBLinearCurvatureSymmetry
/-! Genuine TT Ricci variation with normal-coordinate covariant
Hessian. The four contractions below come from the six-term
Palatini expression by symmetry and exchange of dummy indices.
The TT derivative-of-divergence and derivative-of-trace relations
are the corresponding covariant second-order conditions, separate
from mere trace and first divergence at a point. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBLinear
open Matrix Real
open scoped BigOperators
variable {ι:Type*}[Fintype ι][DecidableEq ι]

def contract(G:Mat ι)(f:ι→ι→ℝ):ℝ:=∑k:ι,∑l:ι,G⁻¹ k l*f k l
theorem contract_add(G:Mat ι)(f h:ι→ι→ℝ):
    contract G (fun k l=>f k l+h k l)=contract G f+contract G h:=by
  simp only [contract,mul_add,Finset.sum_add_distrib]
theorem contract_sub(G:Mat ι)(f h:ι→ι→ℝ):
    contract G (fun k l=>f k l-h k l)=contract G f-contract G h:=by
  simp only [contract,mul_sub,Finset.sum_sub_distrib]
theorem contract_div(G:Mat ι)(f:ι→ι→ℝ)(d:ℝ):
    contract G (fun k l=>f k l/d)=contract G f/d:=by
  simp only [contract,mul_div_assoc,Finset.sum_div]
theorem contract_swap(G:Mat ι)(sym:∀k l,G⁻¹ k l=G⁻¹ l k)(f:ι→ι→ℝ):
    contract G (fun k l=>f l k)=contract G f:=by
  unfold contract
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro k _
  apply Finset.sum_congr rfl;intro l _
  rw [sym l k]

theorem normalHessian_sym(G H:Mat ι)(E F:DDMat ι)
    (symH:∀i j,H i j=H j i)(symF:∀a b i j,F a b i j=F a b j i)(a b i j:ι):
    normalHessian G H E F a b i j=normalHessian G H E F a b j i:=by
  unfold normalHessian
  rw [symF a b i j]
  congr 1
  apply Finset.sum_congr rfl;intro p _
  rw [symH p j,symH i p]
  ring

def roughLaplacian(G:Mat ι)(Q:DDMat ι)(i j:ι):ℝ:=
  contract G (fun k l=>Q k l i j)
def divDerivative(G:Mat ι)(Q:DDMat ι)(a j:ι):ℝ:=
  contract G (fun k l=>Q a k l j)
def traceHessian(G:Mat ι)(Q:DDMat ι)(a b:ι):ℝ:=
  contract G (fun k l=>Q a b l k)

theorem covariant_four_terms(G:Mat ι)(Q:DDMat ι)(symI:∀k l,G⁻¹ k l=G⁻¹ l k)
    (symQ:∀a b i j,Q a b i j=Q a b j i)(i j:ι):
    contract G (fun k l=>low (Q k) l i j-low (Q j) l i k)=
      (contract G (fun k l=>Q k i l j)+contract G (fun k l=>Q k j l i)-
      roughLaplacian G Q i j-traceHessian G Q j i)/2:=by
  have E:(fun k l=>low (Q k) l i j-low (Q j) l i k)=fun k l=>
      (((((Q k i l j+Q k j l i)-Q k l i j)-Q j i l k)-Q j k l i)+Q j l i k)/2:=by
    funext k l;unfold low;ring
  have K:contract G (fun k l=>Q j l i k)=contract G (fun k l=>Q j k l i):=by
    simp_rw [symQ j _ i _]
    exact contract_swap G symI (fun k l=>Q j k l i)
  rw [E,contract_div]
  simp only [contract_add,contract_sub,roughLaplacian,traceHessian,K]
  ring

theorem TT_four_terms(G H:Mat ι)(E F:DDMat ι)
    (symG:∀k l,G⁻¹ k l=G⁻¹ l k)
    (symE:∀a b i j,E a b i j=E a b j i)
    (symH:∀i j,H i j=H j i)(symF:∀a b i j,F a b i j=F a b j i)
    (tr:∀a b,traceHessian G (normalHessian G H E F) a b=0)(i j:ι):
    linearRicci G H E F i j=
      (contract G (fun k l=>normalHessian G H E F k i l j)+
        contract G (fun k l=>normalHessian G H E F k j l i)-
        roughLaplacian G (normalHessian G H E F) i j)/2:=by
  rw [covariant_linearRicci G H E F symE symH]
  change contract G _=_
  rw [covariant_four_terms G _ symG (normalHessian_sym G H E F symH symF) i j,tr,sub_zero]

#print axioms covariant_four_terms
#print axioms TT_four_terms
end AdS5CFT4.Gauge.IIBLinear
