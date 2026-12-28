import AdS5CFT4.Gauge.STULongConstraintSolve
import AdS5CFT4.Gauge.STULongSigmaConservation
/-! Residual constraint closure. On an actual background solution,
the contracted geometric Bianchi identity and the true matter
Noether identity give vanishing background divergence of the
linearized Einstein-minus-matter residual. If radial constraints
vanish on a radial interval, the mixed residual has only slice
components. Their three physical covariant divergence equations
force all of them to vanish whenever the same constraint
determinant is nonzero. No propagation assumption is inserted. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset
open scoped BigOperators
def sliceMixed(M:Base)(R:TripleC)(a b:N):ℂ:=
  if a=0∧b=0 then -R.u else if a=0∧b=2 then -R.v/(M.A:ℂ)
  else if a=2∧b=0 then R.v/(M.C:ℂ) else if a=2∧b=2 then R.w else 0
def bgΓ(M:Base)(B:BgJet)(a b c:N):ℝ:=christoffel (staticJ M) (bgFirst B) a b c
def residualDiv(M:Base)(B:BgJet)(s p:ℂ)(R:TripleC)(b:N):ℂ:=
  s*sliceMixed M R 0 b+p*sliceMixed M R 2 b+
    (∑a:N,∑c:N,((bgΓ M B a a c:ℂ)*sliceMixed M R c b-
      (bgΓ M B c a b:ℂ)*sliceMixed M R a c))
theorem actual_div_t(M:Base)(B:BgJet)(s p:ℂ)(R:TripleC):
    residualDiv M B s p R 0= -s*R.u+p/(M.C:ℂ)*R.v:=by
  norm_num [residualDiv,sliceMixed,bgΓ,christoffel,staticJ,bgFirst,diag3,er,Fin.sum_univ_three]
  ring
theorem actual_div_z(M:Base)(B:BgJet)(s p:ℂ)(R:TripleC):
    residualDiv M B s p R 2= -s/(M.A:ℂ)*R.v+p*R.w:=by
  norm_num [residualDiv,sliceMixed,bgΓ,christoffel,staticJ,bgFirst,diag3,er,Fin.sum_univ_three]
  ring
theorem actual_div_r(M:Base)(B:BgJet)(s p:ℂ)(R:TripleC):
    residualDiv M B s p R 1=((radialAlpha M B:ℂ)*R.u-(radialGamma M B:ℂ)*R.w)/2:=by
  norm_num [residualDiv,sliceMixed,bgΓ,christoffel,staticJ,bgFirst,diag3,er,Fin.sum_univ_three,radialAlpha,radialGamma]
  push_cast
  ring
theorem residual_all_zero(M:Base)(B:BgJet)(s p:ℂ)(R:TripleC)(hn:conDet M B s p≠0)
    (onShell:∀b:N,residualDiv M B s p R b=0):
    R.u=0∧R.v=0∧R.w=0:=by
  have H1:=onShell 0
  have H2:=onShell 2
  have H3:=onShell 1
  rw [actual_div_t] at H1
  rw [actual_div_z] at H2
  rw [actual_div_r] at H3
  have H3a:=(div_eq_zero_iff.mp H3).resolve_right (by norm_num: (2:ℂ)≠0)
  have U:conDet M B s p*R.u=0:=by
    unfold conDet
    linear_combination (radialGamma M B:ℂ)*s/(M.A:ℂ)*H1+(radialGamma M B:ℂ)*p/(M.C:ℂ)*H2+p^2/(M.C:ℂ)*H3a
  have V:conDet M B s p*R.v=0:=by
    unfold conDet
    linear_combination (radialAlpha M B:ℂ)*p*H1+(radialGamma M B:ℂ)*s*H2+p*s*H3a
  have W:conDet M B s p*R.w=0:=by
    unfold conDet
    linear_combination (radialAlpha M B:ℂ)*s/(M.A:ℂ)*H1+(radialAlpha M B:ℂ)*p/(M.C:ℂ)*H2+s^2/(M.A:ℂ)*H3a
  exact ⟨(mul_eq_zero.mp U).resolve_left hn,(mul_eq_zero.mp V).resolve_left hn,(mul_eq_zero.mp W).resolve_left hn⟩
#print axioms actual_div_r
#print axioms residual_all_zero
end AdS5CFT4.Gauge.STULongDual
