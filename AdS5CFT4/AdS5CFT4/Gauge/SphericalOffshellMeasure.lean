import AdS5CFT4.Gauge.SphericalOffshellFlux
/-! Actual volume and extrinsic trace of the smooth off-shell lapse.
The old static volume r³ is not valid when N ≠√f. Both Gram
determinants and the actual outward normal Lie-derivative trace
are recomputed. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphericalOffshell
open Real Filter Set Matrix
open AdS5CFT4.Moduli.Global (F mass outside_pos)
open scoped Topology BigOperators
def gram(N f:ℝ→ℝ)(u:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=
  diagonal ![(N u)^2,(f u)⁻¹,u^2,u^2,u^2]
def edgeCoeffs(N:ℝ→ℝ)(u:ℝ):Fin 4→ℝ:=![(N u)^2,u^2,u^2,u^2]
def edgeGram(N:ℝ→ℝ)(u:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=diagonal (edgeCoeffs N u)
def traceK(N f:ℝ→ℝ)(u:ℝ):ℝ:=Real.sqrt (f u)/2*∑i:Fin 4,
  deriv (fun t=>edgeCoeffs N t i) u/edgeCoeffs N u i
theorem actual_measures {N f:ℝ→ℝ}{u:ℝ}(up:0<u)(np:0<N u)(fp:0<f u):
    Real.sqrt (gram N f u).det=N u*u^3/Real.sqrt (f u)∧
    Real.sqrt (edgeGram N u).det=N u*u^3:=by
  have E:(gram N f u).det=(N u*u^3/Real.sqrt (f u))^2:=by
    simp [gram,Matrix.det_diagonal,Fin.prod_univ_succ,div_pow,Real.sq_sqrt fp.le]
    ring
  have Q:(edgeGram N u).det=(N u*u^3)^2:=by
    simp [edgeGram,edgeCoeffs,Matrix.det_diagonal,Fin.prod_univ_succ]
    ring
  rw [E,Q,Real.sqrt_sq (by positivity),Real.sqrt_sq (by positivity)]
  exact ⟨rfl,rfl⟩
theorem actual_gh_density {N f:ℝ→ℝ}{u J:ℝ}(up:0<u)(np:0<N u)(fp:0<f u)
    (D:HasDerivAt N J u):
    Real.sqrt (edgeGram N u).det*traceK N f u=
      u^3*Real.sqrt (f u)*J+3*N u*u^2*Real.sqrt (f u):=by
  have X:deriv (fun t:ℝ=>t^2) u=2*u:=by simpa using ((hasDerivAt_id' u).pow 2).deriv
  have E:deriv (fun t=>(N t)^2) u=2*N u*J:=by
    change deriv (N^2) u=_
    simpa using (D.pow 2).deriv
  rw [(actual_measures up np fp).2]
  simp [traceK,edgeCoeffs,Fin.sum_univ_succ,E,X]
  field_simp [up.ne',np.ne'];ring
theorem actual_gh_regular {L h K u:ℝ}(lp:0<L)(hp:0<h)(kp:0<K)(hu:h<u):
    Real.sqrt (edgeGram (lapse L h K) u).det*traceK (lapse L h K) (F L (mass L h)) u=
      regularFlux L h K u+3*fRad (c0 L h K) h u*u^2*F L (mass L h) u:=by
  have P:=outside_pos lp hp hu
  rw [actual_gh_density (hp.trans hu) (actual_lapse_pos lp hp kp hu) P (actual_lapse_jet lp hp hu)]
  have E:=actual_regular_flux (K:=K) lp hp hu
  unfold lapFlux at E
  rw [E]
  unfold lapse fRad
  have S:=Real.sq_sqrt P.le
  linear_combination 3*factor (c0 L h K) (u^2-h^2)*u^2*S
def rawDensity(L h K u:ℝ):ℝ:=
  Real.sqrt (gram (lapse L h K) (F L (mass L h)) u).det*
    (scalar (lapse L h K) (F L (mass L h)) u+12/L^2)
theorem actual_density_flux {L h K u:ℝ}(lp:0<L)(hp:0<h)(kp:0<K)(hu:h<u):
    rawDensity L h K u= -2*fluxD L h K u:=by
  unfold rawDensity
  rw [(actual_measures (hp.trans hu) (actual_lapse_pos lp hp kp hu) (outside_pos lp hp hu)).1]
  exact actual_bulk_density_regular lp hp kp hu
#print axioms actual_measures
#print axioms actual_gh_regular
#print axioms actual_density_flux
end AdS5CFT4.Gauge.SphericalOffshell
