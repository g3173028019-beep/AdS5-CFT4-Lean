import AdS5CFT4.SUSY.FiniteColorWeightedBargmann
import AdS5CFT4.SUSY.SL2FiniteDoubleDeriv
/-! Reuse a nonzero diagonal coordinate scaling for actual
projected trace operators, not for a symbolic trace-label
vector. Each quartic trace scales with its four actual
letter weights. This transports existing rank relations and
independence certificates across different jet normalizations. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.FiniteColorWeighted
open SL2Finite
set_option backward.isDefEq.respectTransparency false
variable {K N:ℕ}
lemma rescale_Z(s:Fin K→ℂ)(a:Fin K):((Z (N:=N) a).map (rescale s))=s a • Z a:=by
 apply Matrix.ext;intro i j
 simp only [Matrix.map_apply,Z,rescaleX,Matrix.smul_apply,MvPolynomial.smul_eq_C_mul]
lemma rescale_S(s:Fin K→ℂ)(a:Fin K):((S (N:=N) a).map (rescale s))=s a • S a:=by
 have J:rescale (N:=N) s ((Z a).trace)=s a • (Z a:Mat N (Poly K N)).trace:=by
   rw [AddMonoidHom.map_trace,rescale_Z,Matrix.trace_smul]
 apply Matrix.ext;intro i j
 change rescale s (S a i j)=_
 simp only [S,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,map_sub,map_mul,Z,rescaleX,J,ic,rescaleC,MvPolynomial.smul_eq_C_mul]
 by_cases E:i=j <;>simp [Matrix.one_apply,E]<;>ring
theorem rescale_T4(s:Fin K→ℂ)(a b c d:Fin K):
 rescale s (T4 N a b c d)=(s a*s b*s c*s d) • T4 N a b c d:=by
 unfold T4
 rw [AddMonoidHom.map_trace,Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,rescale_S,rescale_S,rescale_S,rescale_S]
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul,Matrix.trace_smul]
 congr 1;ring
theorem rescale_T22(s:Fin K→ℂ)(a b c d:Fin K):
 rescale s (T22 N a b c d)=(s a*s b*s c*s d) • T22 N a b c d:=by
 unfold T22 T2
 rw [map_mul,AddMonoidHom.map_trace,AddMonoidHom.map_trace,Matrix.map_mul,Matrix.map_mul,rescale_S,rescale_S,rescale_S,rescale_S]
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul,Matrix.trace_smul]
 congr 1;ring
#print axioms rescale_T4
#print axioms rescale_T22
end AdS5CFT4.SUSY.FiniteColorWeighted
