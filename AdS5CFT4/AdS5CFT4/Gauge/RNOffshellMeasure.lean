import AdS5CFT4.Gauge.RNOffshellLapseJet
/-! Actual RN off-shell volume/outer Gibbons–Hawking trace and
fixed-electric-flux boundary Legendre term. The generic Gram
and GH algebra is isolated from the older SphericalOffshellMeasure
to avoid the unrelated long neutral bolt/phase closure. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNOffshell
open Real Complex Set Matrix
open scoped BigOperators Topology
open AdS5CFT4.Moduli.Black
open AdS5CFT4.Moduli.Black.Ix
def gram(L h a K r:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=
  diagonal ![(N L h a K r)^2,(f L h a r)⁻¹,r^2,r^2,r^2]
def edgeCoeffs(L h a K r:ℝ):Fin 4→ℝ:=![(N L h a K r)^2,r^2,r^2,r^2]
def edgeGram(L h a K r:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=diagonal (edgeCoeffs L h a K r)
def traceK(L h a K r:ℝ):ℝ:=sqrt (f L h a r)/2*∑i:Fin 4,
  deriv (fun s=>edgeCoeffs L h a K s i) r/edgeCoeffs L h a K r i
theorem actual_measures{L h a K r:ℝ}(lp:0<L)(hp:0<h)(kp:0<K)(T:0<d0 L h a)(hr:h<r):
    sqrt (gram L h a K r).det=volume L h a K r∧
      sqrt (edgeGram L h a K r).det=N L h a K r*r^3:=by
  have rp:=hp.trans hr
  have fp:=f_ext_pos lp hp T hr
  have np:=N_positive lp hp kp T hr
  have n0:=n_positive hp kp T hr.le
  have E:(gram L h a K r).det=(volume L h a K r)^2:=by
    simp [gram,Matrix.det_diagonal,Fin.prod_univ_succ,volume,N,mul_pow,sq_sqrt fp.le]
    field_simp [fp.ne'] <;>ring
  have Q:(edgeGram L h a K r).det=(N L h a K r*r^3)^2:=by
    simp [edgeGram,edgeCoeffs,Matrix.det_diagonal,Fin.prod_univ_succ]
    ring
  rw [E,Q,sqrt_sq (by unfold volume;positivity),sqrt_sq (by positivity)]
  exact ⟨rfl,rfl⟩
theorem actual_gh{L h a K r:ℝ}(lp:0<L)(hp:0<h)(kp:0<K)(T:0<d0 L h a)(hr:h<r):
    sqrt (edgeGram L h a K r).det*traceK L h a K r=
      regularFlux L h a K r+3*n L h a K r*r^2*f L h a r:=by
  have rp:=hp.trans hr
  have fp:=f_ext_pos lp hp T hr
  have np:=N_positive lp hp kp T hr
  have X:deriv (fun t:ℝ=>t^2) r=2*r:=by simpa using ((hasDerivAt_id' r).pow 2).deriv
  have E:deriv (fun t=>(N L h a K t)^2) r=2*N L h a K r*ND L h a K r:=by
    change deriv ((N L h a K)^2) r=_
    simpa using ((N_jet (K:=K) lp hp T hr).pow 2).deriv
  have G:sqrt (edgeGram L h a K r).det*traceK L h a K r=
      r^3*sqrt (f L h a r)*ND L h a K r+3*N L h a K r*r^2*sqrt (f L h a r):=by
    rw [(actual_measures lp hp kp T hr).2]
    simp [traceK,edgeCoeffs,Fin.sum_univ_succ,E,X]
    field_simp [rp.ne',np.ne'];ring
  have H:=actual_lap_regular (K:=K) lp hp T hr
  unfold AdS5CFT4.Gauge.SphericalOffshell.lapFlux at H
  rw [G,H]
  unfold N
  linear_combination 3*n L h a K r*r^2*(sq_sqrt fp.le)
-- Actual full bilinear F_E² is a finite contraction in the
-- noncoordinate orthogonal frame, with precisely the two
-- antisymmetric electric slots surviving.
def csum(f:Ix→ℂ):ℂ:=f .v+f .r+∑i:Fin 3,f (.x i)
def invariant(L h a K r:ℝ):ℂ:=
  csum (fun i=>csum (fun j=>electricForm L h a K r i j*raised L h a K r i j))
theorem actual_invariant{L h a K r:ℝ}(lp:0<L)(hp:0<h)(kp:0<K)(T:0<d0 L h a)(hr:h<r):
    invariant L h a K r=((-8*a^2/r^6:ℝ):ℂ):=by
  rw [←actual_electric_squared lp hp kp T hr]
  unfold invariant csum
  simp [electricForm,raised,Fin.sum_univ_three,Fin.sum_univ_two] <;>ring
def actionDensity(L h a K r:ℝ):ℝ:=
  sqrt (gram L h a K r).det*(AdS5CFT4.Gauge.SphericalOffshell.scalar
    (N L h a K) (f L h a) r+12/L^2-(invariant L h a K r).re/4)
theorem actual_actionDensity{L h a K r:ℝ}(lp:0<L)(hp:0<h)(kp:0<K)(T:0<d0 L h a)(hr:h<r):
    actionDensity L h a K r= -2*fluxD L h a K r+2*a*pd L h a K r:=by
  unfold actionDensity
  rw [(actual_measures lp hp kp T hr).1,actual_invariant lp hp kp T hr,Complex.ofReal_re]
  convert actual_bulk_density lp hp kp T hr using 1
  unfold rawDensity;ring
def boundaryLegendreDensity(L h a K r:ℝ):ℝ:=
  -(sqrt (edgeGram L h a K r).det/sqrt (f L h a r))*
      (raised L h a K r .r .v*(Complex.I*(p L h a K r:ℂ))).re
theorem actual_boundary_legendre{L h a K r:ℝ}(lp:0<L)(hp:0<h)(kp:0<K)(T:0<d0 L h a)(hr:h<r):
    boundaryLegendreDensity L h a K r=2*a*p L h a K r:=by
  have F:=f_ext_pos lp hp T hr
  have S:=sqrt_pos.mpr F
  have V:sqrt (edgeGram L h a K r).det/sqrt (f L h a r)=volume L h a K r:=by
    rw [(actual_measures lp hp kp T hr).2]
    unfold N volume
    field_simp [S.ne']
  unfold boundaryLegendreDensity
  rw [V]
  have J:((volume L h a K r:ℂ)*raised L h a K r .r .v*(Complex.I*(p L h a K r:ℂ))).re=
      (-2*a*p L h a K r):=by
    change (flux L h a K r*(Complex.I*(p L h a K r:ℂ))).re=_
    rw [actual_flux lp hp kp T hr]
    simp [Complex.mul_re,Complex.mul_im] <;>ring
  rw [mul_assoc,Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at J
  linarith
#print axioms actual_measures
#print axioms actual_gh
#print axioms actual_actionDensity
#print axioms actual_boundary_legendre
end AdS5CFT4.Gauge.RNOffshell
