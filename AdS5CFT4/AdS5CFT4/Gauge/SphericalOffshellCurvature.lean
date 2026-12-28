import AdS5CFT4.Gauge.SphericalOffshellConnection
/-! Actual diagonal Ricci and scalar for arbitrary lapse N and
spatial profile f. For the Schwarzschild family the *spatial*
Hamiltonian constraint, not the full off-shell Einstein equation,
fixes R_spatial=−12/L². The surviving action density is an exact
radial flux derivative. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphericalOffshell
open Real Filter Set
open AdS5CFT4.Moduli.Black
open AdS5CFT4.Moduli.Black.Ix
open AdS5CFT4.Moduli.Global (F FD FDD mass dF ddF angular bracketCoeff)
open scoped Topology
def closedRic(u N ND NDD f d:ℝ):Ix→ℝ
  | v=> -N*(f*NDD+(d/2+3*f/u)*ND)
  | r=> -NDD/N-d*ND/(2*f*N)-3*d/(2*u*f)
  | x _=>2*(1-f)-u*d/2-u*f*ND/N
theorem actual_ricci {N J f d:ℝ→ℝ}{u h NDD dd:ℝ}
    (up:0<u)(uh:h<u)(np:0<N u)(fp:0<f u)
    (Jn:∀t>h,HasDerivAt N (J t) t)(Jf:∀t>h,HasDerivAt f (d t) t)
    (Kn:HasDerivAt J NDD u)(Kf:HasDerivAt d dd u)(a:Ix):
    ricDiag N f u a=closedRic u (N u) (J u) NDD (f u) (d u) a:=by
  unfold ricDiag
  rw [actual_radial_piece up uh np fp Jn Jf Kn Kf a]
  simp only [actual_symbols up np fp (Jn u uh) (Jf u uh)]
  rcases a with (_|_|i) <;>try fin_cases i
  all_goals norm_num [sym,sum5,Fin.sum_univ_three,radialPiece,closedRic,angular,bracketCoeff,
    AdS4CFT3.OneLoop.Frame.eps,actual_trace_jet up uh np fp Jn Jf Kn Kf]
  all_goals field_simp [up.ne',np.ne',fp.ne'] <;>ring
def scalar(N f:ℝ→ℝ)(u:ℝ):ℝ:=sum5 (fun a=>ricDiag N f u a/diag N f u a)
def spatialScalar(u f d:ℝ):ℝ:= -3*d/u+6*(1-f)/u^2
theorem actual_scalar {N J f d:ℝ→ℝ}{u h NDD dd:ℝ}
    (up:0<u)(uh:h<u)(np:0<N u)(fp:0<f u)
    (Jn:∀t>h,HasDerivAt N (J t) t)(Jf:∀t>h,HasDerivAt f (d t) t)
    (Kn:HasDerivAt J NDD u)(Kf:HasDerivAt d dd u):
    scalar N f u=spatialScalar u (f u) (d u)-
      (2*f u*NDD+((d u)+6*f u/u)*J u)/N u:=by
  unfold scalar
  simp_rw [actual_ricci up uh np fp Jn Jf Kn Kf]
  simp [sum5,closedRic,diag,Fin.sum_univ_three,spatialScalar]
  field_simp [up.ne',np.ne',fp.ne'];ring
theorem actual_Hamiltonian_constraint {L u:ℝ}(lp:0<L)(up:0<u)(m:ℝ):
    spatialScalar u (F L m u) (FD L m u)= -12/L^2:=by
  unfold spatialScalar F FD
  field_simp [lp.ne',up.ne'];ring
def lapFlux(f J:ℝ→ℝ)(u:ℝ):ℝ:=u^3*Real.sqrt (f u)*J u
theorem actual_lap_flux_jet {f J:ℝ→ℝ}{u d NDD:ℝ}(fp:0<f u)
    (D:HasDerivAt f d u)(E:HasDerivAt J NDD u):
    HasDerivAt (lapFlux f J)
      (3*u^2*Real.sqrt (f u)*J u+u^3*(d/(2*Real.sqrt (f u)))*J u+u^3*Real.sqrt (f u)*NDD) u:=by
  have Q:=((Real.hasDerivAt_sqrt fp.ne').comp u D)
  apply ((((hasDerivAt_id' u).pow 3).mul Q).mul E).congr_deriv
  simp;ring
def actionDensity(L:ℝ)(N f:ℝ→ℝ)(u:ℝ):ℝ:=
  N u*u^3/Real.sqrt (f u)*(scalar N f u+12/L^2)
theorem actual_bulk_density {L h u NDD:ℝ}(lp:0<L)(hp:0<h)(up:0<u)(uh:h<u)
    {N J:ℝ→ℝ}(np:0<N u)(fp:0<F L (mass L h) u)
    (Jn:∀t>h,HasDerivAt N (J t) t)(Kn:HasDerivAt J NDD u):
    actionDensity L N (F L (mass L h)) u=
      -2*deriv (lapFlux (F L (mass L h)) J) u:=by
  unfold actionDensity
  rw [actual_scalar up uh np fp Jn (fun t ht=>dF L (mass L h) (hp.trans ht)) Kn (ddF L (mass L h) up),
    actual_Hamiltonian_constraint lp up,(actual_lap_flux_jet fp (dF L (mass L h) up) Kn).deriv]
  have R:=Real.sq_sqrt fp.le
  have Z:(Real.sqrt (F L (mass L h) u))≠0:=(Real.sqrt_pos.mpr fp).ne'
  field_simp [Z,np.ne',up.ne']
  rw [R]
  ring
#print axioms actual_ricci
#print axioms actual_scalar
#print axioms actual_bulk_density
end AdS5CFT4.Gauge.SphericalOffshell
