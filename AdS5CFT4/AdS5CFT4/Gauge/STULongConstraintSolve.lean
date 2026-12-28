import AdS5CFT4.Gauge.STULongHamiltonian
import AdS5CFT4.Gauge.STULongMatterHamiltonian
/-! Exact algebraic solution of the three physical radial
Einstein constraints. No division by k or frequency individually:
the only exceptional locus is the true determinant. On its
complement the three radial derivatives are not independent data. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex
def radialAlpha(M:Base)(B:BgJet):ℝ:=B.A1/M.A
def radialGamma(M:Base)(B:BgJet):ℝ:=B.C1/M.C
structure TripleC where
  u : ℂ
  v : ℂ
  w : ℂ
theorem triple_ext {d e:TripleC}(U:d.u=e.u)(V0:d.v=e.v)(W:d.w=e.w):d=e:=by
  cases d;cases e;simp_all
def conDet(M:Base)(B:BgJet)(s p:ℂ):ℂ:=
  (radialAlpha M B:ℂ)*p^2/(M.C:ℂ)-(radialGamma M B:ℂ)*s^2/(M.A:ℂ)
def linearCon(M:Base)(B:BgJet)(s p:ℂ)(d:TripleC):TripleC where
  u:=p/(M.C:ℂ)*d.v-s*d.w
  v:= -p*d.u-s/(M.A:ℂ)*d.v
  w:=(radialGamma M B:ℂ)*d.u+(radialAlpha M B:ℂ)*d.w
def solveCon(M:Base)(B:BgJet)(s p:ℂ)(F:TripleC):TripleC where
  u:=(-(radialAlpha M B:ℂ)*s/(M.A:ℂ)*F.u-(radialAlpha M B:ℂ)*p/(M.C:ℂ)*F.v-s^2/(M.A:ℂ)*F.w)/conDet M B s p
  v:=((radialAlpha M B:ℂ)*p*F.u+(radialGamma M B:ℂ)*s*F.v+p*s*F.w)/conDet M B s p
  w:=((radialGamma M B:ℂ)*s/(M.A:ℂ)*F.u+(radialGamma M B:ℂ)*p/(M.C:ℂ)*F.v+p^2/(M.C:ℂ)*F.w)/conDet M B s p
theorem solution_from_constraints(M:Base)(B:BgJet)(s p:ℂ)(F d:TripleC)(hn:conDet M B s p≠0)
    (H:linearCon M B s p d=F):d=solveCon M B s p F:=by
  have E1:=congrArg TripleC.u H
  have E2:=congrArg TripleC.v H
  have E3:=congrArg TripleC.w H
  change p/(M.C:ℂ)*d.v-s*d.w=F.u at E1
  change -p*d.u-s/(M.A:ℂ)*d.v=F.v at E2
  change (radialGamma M B:ℂ)*d.u+(radialAlpha M B:ℂ)*d.w=F.w at E3
  apply triple_ext
  · change d.u= _
    apply (eq_div_iff hn).mpr
    unfold conDet
    linear_combination (-(radialAlpha M B:ℂ)*s/(M.A:ℂ))*E1-(radialAlpha M B:ℂ)*p/(M.C:ℂ)*E2-s^2/(M.A:ℂ)*E3
  · change d.v= _
    apply (eq_div_iff hn).mpr
    unfold conDet
    linear_combination (radialAlpha M B:ℂ)*p*E1+(radialGamma M B:ℂ)*s*E2+p*s*E3
  · change d.w= _
    apply (eq_div_iff hn).mpr
    unfold conDet
    linear_combination (radialGamma M B:ℂ)*s/(M.A:ℂ)*E1+(radialGamma M B:ℂ)*p/(M.C:ℂ)*E2+p^2/(M.C:ℂ)*E3
theorem constraints_of_solution(M:Base)(B:BgJet)(s p:ℂ)(F:TripleC)(hn:conDet M B s p≠0):
    linearCon M B s p (solveCon M B s p F)=F:=by
  apply triple_ext <;>simp only [linearCon,solveCon] <;>
    field_simp [hn,ofReal_ne_zero.mpr M.Apos.ne',ofReal_ne_zero.mpr M.Cpos.ne'] <;>
    unfold conDet <;>field_simp [ofReal_ne_zero.mpr M.Apos.ne',ofReal_ne_zero.mpr M.Cpos.ne'] <;>ring
theorem true_constraint_solve(M:Base)(B:BgJet)(s p:ℂ)(F d:TripleC)(hn:conDet M B s p≠0):
    linearCon M B s p d=F↔d=solveCon M B s p F:=by
  constructor
  · exact solution_from_constraints M B s p F d hn
  · intro H;rw [H];exact constraints_of_solution M B s p F hn
#print axioms solution_from_constraints
#print axioms constraints_of_solution
#print axioms true_constraint_solve
end AdS5CFT4.Gauge.STULongDual
