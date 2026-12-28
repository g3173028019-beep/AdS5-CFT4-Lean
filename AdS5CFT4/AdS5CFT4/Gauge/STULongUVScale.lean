import AdS5CFT4.Gauge.STULongFuchsCoefficients
/-! Independent ultraviolet inverse-areal compactification of
the actual unequal-R longitudinal state. The off-diagonal
metric is normalized by r^6, and the six matter velocities are
r φ'. The metric derivative Cramer rows have a nonsingular
finite leading symbol after scaling by t=1/r. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset
open scoped BigOperators
def uvFromStatic(M:Base)(B:BgJet)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(t:ℂ):HorCoeff where
  A:=t^6*(M.A:ℂ)
  C:=t^6*(M.C:ℂ)
  D:=t^2*(M.D:ℂ)
  α:=(radialAlpha M B:ℂ)/t
  γ:=(radialGamma M B:ℂ)/t
  Bp:=(P.Bp:ℂ)/t
  xp:=fun i=>(P.xp i:ℂ)/t
  q:=fun i=>(P.q i:ℂ)
  Y0:=fun i=>(Y P.B (P.x i):ℂ)/t^4
  U0:=fun i=>(U P.L P.B (P.x i):ℂ)/t^4
  ell:=(L:ℂ)/t
  ellq:=fun i=>(Lq i:ℂ)/t
def uvToStatic(t:ℂ)(a:State15):State15:=
  ![a 0,a 1/t^6,a 2,a 3,t*a 4,a 5,t*a 6,a 7,t*a 8,
    a 9,t*a 10,a 11,t*a 12,a 13,t*a 14]
def uvScaleD(t:ℂ)(d:TripleC):TripleC:=⟨d.u/t,t^5*d.v,d.w/t⟩
def uvScaleR(t:ℂ)(d:TripleC):TripleC:=⟨d.u/t,d.v/t,d.w/t^2⟩
theorem uv_det_actual(M:Base)(B:BgJet)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(t s p:ℂ)(ht:t≠0):
    horDet (uvFromStatic M B P L Lq t) s p=conDet M B s p/t^7:=by
  unfold horDet uvFromStatic conDet
  field_simp [ht,ofReal_ne_zero.mpr M.Apos.ne',ofReal_ne_zero.mpr M.Cpos.ne'] <;>ring
theorem uv_linear_actual(M:Base)(B:BgJet)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(t s p:ℂ)(ht:t≠0)(d:TripleC):
    horLin (uvFromStatic M B P L Lq t) s p (uvScaleD t d)=uvScaleR t (linearCon M B s p d):=by
  apply triple_ext <;>simp only [horLin,uvFromStatic,uvScaleD,uvScaleR,linearCon] <;>
    field_simp [ht,ofReal_ne_zero.mpr M.Apos.ne',ofReal_ne_zero.mpr M.Cpos.ne'] <;>ring
theorem uv_solve_actual(M:Base)(B:BgJet)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(t s p:ℂ)(ht:t≠0)
    (nd:conDet M B s p≠0)(F:TripleC):
    horSolve (uvFromStatic M B P L Lq t) s p (uvScaleR t F)=uvScaleD t (solveCon M B s p F):=by
  symm
  have na:(uvFromStatic M B P L Lq t).A≠0:=mul_ne_zero (pow_ne_zero _ ht) (ofReal_ne_zero.mpr M.Apos.ne')
  have nc:(uvFromStatic M B P L Lq t).C≠0:=mul_ne_zero (pow_ne_zero _ ht) (ofReal_ne_zero.mpr M.Cpos.ne')
  apply (hor_solve_iff _ _ _ _ _ na nc _).mp
  · rw [uv_linear_actual _ _ _ _ _ _ _ _ ht,constraints_of_solution _ _ _ _ _ nd]
  · rw [uv_det_actual _ _ _ _ _ _ _ _ ht];exact div_ne_zero nd (pow_ne_zero _ ht)
#print axioms uv_linear_actual
#print axioms uv_solve_actual
end AdS5CFT4.Gauge.STULongDual
