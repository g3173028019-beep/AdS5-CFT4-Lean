import AdS5CFT4.SUSY.TwistSolitonCurvature
/-! Sparse evaluation of the same literal coordinate Ricci tensor.
The sparsity proof for a single connection term is separate so
the finite Ricci sums do not repeatedly expand all zero delta
products. No full project build is required. -/
noncomputable section
open Real BigOperators
namespace AdS5CFT4.SUSY.SpatialSoliton
def sparseΓ(g dg:Ix→ℝ)(a b c:Ix):ℝ:=
 if a=rd then
   if b=c then (if b=rd then dg rd/(2*g rd) else -dg b/(2*g rd)) else 0
 else if (b=rd∧c=a)∨(c=rd∧b=a) then dg a/(2*g a) else 0
def sparseD(g dg ddg:Ix→ℝ)(a b c:Ix):ℝ:=
 if a=rd then
   if b=c then (if b=rd then ddg rd/(2*g rd)-dg rd*dg rd/(2*(g rd)^2)
      else -ddg b/(2*g rd)+dg b*dg rd/(2*(g rd)^2)) else 0
 else if (b=rd∧c=a)∨(c=rd∧b=a) then ddg a/(2*g a)-dg a*dg a/(2*(g a)^2) else 0
lemma sparse_Γ_eq(g dg:Ix→ℝ)(a b c:Ix):Γ g dg a b c=sparseΓ g dg a b c:=by
 by_cases A:a=rd <;>by_cases B:b=rd <;>by_cases C:c=rd <;>by_cases D:a=b <;>by_cases E:a=c <;>by_cases F:b=c <;>
 simp_all [Γ,sparseΓ,δ,eq_comm] <;>ring
lemma sparse_D_eq(g dg ddg:Ix→ℝ)(a b c:Ix):DΓ g dg ddg a b c=sparseD g dg ddg a b c:=by
 by_cases A:a=rd <;>by_cases B:b=rd <;>by_cases C:c=rd <;>by_cases D:a=b <;>by_cases E:a=c <;>by_cases F:b=c <;>
 simp_all [DΓ,sparseD,δ,eq_comm] <;>ring
-- All rows are literal finite sums of the sparse nonzero terms.
set_option maxHeartbeats 650000 in
theorem all_ricci{L r k kp kpp:ℝ}(hL:0<L)(hr:0<r)(hk:0<k)(b c:Ix):
 Ric (gDiag L r k) (dgDiag L r k kp) (ddgDiag L r k kp kpp) b c=
 ricRead L r k kp kpp b c:=by
 unfold Ric
 simp_rw [sparse_Γ_eq,sparse_D_eq]
 fin_cases b<;>fin_cases c<;>
 norm_num [sparseΓ,sparseD,δ,rd,ricRead,gDiag,dgDiag,ddgDiag,baseR,flatR,Fin.sum_univ_succ] <;>
 field_simp [hL.ne',hr.ne',hk.ne'] <;>ring
#print axioms all_ricci
end AdS5CFT4.SUSY.SpatialSoliton
