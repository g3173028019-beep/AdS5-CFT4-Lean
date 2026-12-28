import AdS5CFT4.Gauge.STULongPhysicalLinear
/-! Actual unequal-charge longitudinal horizon Fuchs variables.
Let x=r-H, and write static radial-gauge amplitudes
(u,v,w)=E(U,x V,x W), all six sigma fields φ=E F,
and φ'=E G/x. Here E=x^ν will be supplied with an actual
ordinary derivative. For the constraint solve the derivative
numerators are (x u'/E,v'/E,w'/E); the second and third physical
constraint rows are multiplied by x. This avoids singular
coordinate coefficients while keeping the original equations. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset
open scoped BigOperators
structure HorCoeff where
  A:ℂ
  C:ℂ
  D:ℂ
  α:ℂ
  γ:ℂ
  Bp:ℂ
  xp:N→ℂ
  q:N→ℂ
  Y0:N→ℂ
  U0:N→ℂ
  ell:ℂ
  ellq:N→ℂ
def horFromStatic(M:Base)(B:BgJet)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(x:ℂ):HorCoeff where
  A:=(M.A:ℂ)/x
  C:=M.C
  D:=x*(M.D:ℂ)
  α:=x*(radialAlpha M B:ℂ)
  γ:=radialGamma M B
  Bp:=P.Bp
  xp:=fun i=>(P.xp i:ℂ)
  q:=fun i=>(P.q i:ℂ)
  Y0:=fun i=>(Y P.B (P.x i):ℂ)
  U0:=fun i=>(U P.L P.B (P.x i):ℂ)
  ell:=x*(L:ℂ)
  ellq:=fun i=>x*(Lq i:ℂ)
def horToStatic(x:ℂ)(a:State15):State15:=
  ![a 0,x*a 1,x*a 2,a 3,a 4/x,a 5,a 6/x,a 7,a 8/x,
    a 9,a 10/x,a 11,a 12/x,a 13,a 14/x]
def horDet(J:HorCoeff)(s p:ℂ):ℂ:=J.α*p^2/J.C-J.γ*s^2/J.A
def horSolve(J:HorCoeff)(s p:ℂ)(F:TripleC):TripleC where
  u:=(-J.α*s/J.A*F.u-J.α*p/J.C*F.v-s^2/J.A*F.w)/horDet J s p
  v:=(J.α*p*F.u+J.γ*s*F.v+p*s*F.w)/horDet J s p
  w:=(J.γ*s/J.A*F.u+J.γ*p/J.C*F.v+p^2/J.C*F.w)/horDet J s p
def horLin(J:HorCoeff)(s p:ℂ)(d:TripleC):TripleC where
  u:=p/J.C*d.v-s*d.w
  v:= -p*d.u-s/J.A*d.v
  w:=J.γ*d.u+J.α*d.w
def horScaleD(x:ℂ)(d:TripleC):TripleC:=⟨x*d.u,d.v,d.w⟩
def horScaleR(x:ℂ)(d:TripleC):TripleC:=⟨d.u,x*d.v,x*d.w⟩
theorem hor_det_actual(M:Base)(B:BgJet)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(x s p:ℂ)(hx:x≠0):
    horDet (horFromStatic M B P L Lq x) s p=x*conDet M B s p:=by
  unfold horDet horFromStatic conDet
  field_simp [hx,ofReal_ne_zero.mpr M.Apos.ne',ofReal_ne_zero.mpr M.Cpos.ne'] <;>ring
theorem hor_linear_actual(M:Base)(B:BgJet)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(x s p:ℂ)(hx:x≠0)(d:TripleC):
    horLin (horFromStatic M B P L Lq x) s p (horScaleD x d)=horScaleR x (linearCon M B s p d):=by
  apply triple_ext <;> simp only [horLin,horFromStatic,horScaleD,horScaleR,linearCon] <;>
    field_simp [hx,ofReal_ne_zero.mpr M.Apos.ne',ofReal_ne_zero.mpr M.Cpos.ne'] <;>ring
theorem hor_solve_iff(J:HorCoeff)(s p:ℂ)(F d:TripleC)(na:J.A≠0)(nc:J.C≠0)(nd:horDet J s p≠0):
    horLin J s p d=F↔d=horSolve J s p F:=by
  constructor
  · intro H
    have E1:=congrArg TripleC.u H
    have E2:=congrArg TripleC.v H
    have E3:=congrArg TripleC.w H
    change p/J.C*d.v-s*d.w=F.u at E1
    change -p*d.u-s/J.A*d.v=F.v at E2
    change J.γ*d.u+J.α*d.w=F.w at E3
    apply triple_ext
    · change d.u=_
      apply (eq_div_iff nd).mpr
      unfold horDet
      linear_combination (-J.α*s/J.A)*E1-(J.α*p/J.C)*E2-(s^2/J.A)*E3
    · change d.v=_
      apply (eq_div_iff nd).mpr
      unfold horDet
      linear_combination (J.α*p)*E1+(J.γ*s)*E2+p*s*E3
    · change d.w=_
      apply (eq_div_iff nd).mpr
      unfold horDet
      linear_combination (J.γ*s/J.A)*E1+(J.γ*p/J.C)*E2+p^2/J.C*E3
  · intro H;rw [H]
    apply triple_ext <;>simp only [horLin,horSolve] <;>field_simp [na,nc,nd] <;>
      unfold horDet <;>field_simp [na,nc] <;>ring
theorem hor_solve_actual(M:Base)(B:BgJet)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(x s p:ℂ)(hx:x≠0)
    (nd:conDet M B s p≠0)(F:TripleC):
    horSolve (horFromStatic M B P L Lq x) s p (horScaleR x F)=horScaleD x (solveCon M B s p F):=by
  symm
  apply (hor_solve_iff _ _ _ _ _
    (div_ne_zero (ofReal_ne_zero.mpr M.Apos.ne') hx) (ofReal_ne_zero.mpr M.Cpos.ne') _).mp
  · rw [hor_linear_actual _ _ _ _ _ _ _ _ hx,constraints_of_solution _ _ _ _ _ nd]
  · rw [hor_det_actual _ _ _ _ _ _ _ _ hx];exact mul_ne_zero hx nd
#print axioms hor_linear_actual
#print axioms hor_solve_actual
end AdS5CFT4.Gauge.STULongDual
