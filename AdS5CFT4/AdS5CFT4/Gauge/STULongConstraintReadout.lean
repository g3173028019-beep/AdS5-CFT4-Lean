import AdS5CFT4.Gauge.STULongConstraintFourier
/-! Actual finite-k constraint Cramer system with original
complex Fourier metric and six scalar amplitudes. The relation
to physical real-coordinate residuals is an equivalence. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex
def mom(F:FourierFields):ℂ:=Complex.I*F.k
def metricDr(F:FourierFields):TripleC:=⟨F.t.dr,F.v.dr,F.z.dr⟩
def rhsCon(M:Base)(B:BgJet)(P:RadialMatter)(F:FourierFields):TripleC where
  u:=2*matRt P F+(radialAlpha M B:ℂ)*mom F/(M.C:ℂ)*F.v.val-
       ((radialAlpha M B:ℂ)-(radialGamma M B:ℂ))*F.s*F.z.val/2
  v:=2*matRz P F-(radialGamma M B:ℂ)*F.s/(M.A:ℂ)*F.v.val-
       ((radialGamma M B:ℂ)-(radialAlpha M B:ℂ))*mom F*F.t.val/2
  w:=4*matH M P F+2*(M.D:ℂ)*(F.s^2*F.z.val/(M.A:ℂ)-(mom F)^2*F.t.val/(M.C:ℂ)-
       2*F.s*mom F*F.v.val/((M.A:ℂ)*(M.C:ℂ)))
theorem true_con_readout(M:Base)(B:BgJet)(P:RadialMatter)(F:FourierFields):
    let L:=linearCon M B F.s (mom F) (metricDr F)
    let R:=rhsCon M B P F
    L.u-R.u=2*(geoRt M B F-matRt P F)∧
    L.v-R.v=2*(geoRz M B F-matRz P F)∧
    L.w-R.w=4*(geoH M B F-matH M P F):=by
  dsimp [linearCon,rhsCon,metricDr,geoRt,geoRz,geoH,mom,j1,j2,fGrad,fHess,radialAlpha,radialGamma]
  try simp only [Complex.real_smul]
  push_cast
  refine ⟨?_,?_,?_⟩ <;>norm_num <;>ring
def actualCon(M:Base)(B:BgJet)(P:RadialMatter)(F:FourierFields)(R:ℂ→ₗ[ℝ]ℝ):Prop:=
  locRic M (projVal F R) B (projMetric F R) 1 0=src M (projVal F R) P (projMatter F R) 1 0∧
  locRic M (projVal F R) B (projMetric F R) 1 2=src M (projVal F R) P (projMatter F R) 1 2∧
  δEinsteinRR M (projVal F R) B (projMetric F R)=δSourceRR M (projVal F R) P (projMatter F R)
theorem actual_constraint_iff(M:Base)(B:BgJet)(P:RadialMatter)(F:FourierFields):
    (∀R:ℂ→ₗ[ℝ]ℝ,actualCon M B P F R)↔linearCon M B F.s (mom F) (metricDr F)=rhsCon M B P F:=by
  have E:=true_con_readout M B P F
  constructor
  · intro H
    have V (R:ℂ→ₗ[ℝ]ℝ):
       R (geoRt M B F)=R (matRt P F)∧R (geoRz M B F)=R (matRz P F)∧R (geoH M B F)=R (matH M P F):=by
      rw [proj_geoRt,proj_geoRz,proj_geoH,proj_matRt M,proj_matRz M,proj_matH]
      exact H R
    have A:geoRt M B F=matRt P F:=Complex.ext (V Complex.reLm).1 (V Complex.imLm).1
    have C:geoRz M B F=matRz P F:=Complex.ext (V Complex.reLm).2.1 (V Complex.imLm).2.1
    have D:geoH M B F=matH M P F:=Complex.ext (V Complex.reLm).2.2 (V Complex.imLm).2.2
    apply triple_ext
    · rw [←sub_eq_zero,E.1,A];ring
    · rw [←sub_eq_zero,E.2.1,C];ring
    · rw [←sub_eq_zero,E.2.2,D];ring
  · intro H R
    rw [H] at E
    have A:geoRt M B F=matRt P F:=by
      linear_combination -E.1/2
    have C:geoRz M B F=matRz P F:=by
      linear_combination -E.2.1/2
    have D:geoH M B F=matH M P F:=by
      linear_combination -E.2.2/4
    unfold actualCon
    rw [←proj_geoRt,←proj_geoRz,←proj_geoH,←proj_matRt M,←proj_matRz M,←proj_matH,A,C,D]
    exact ⟨rfl,rfl,rfl⟩
theorem actual_metric_first_order(M:Base)(B:BgJet)(P:RadialMatter)(F:FourierFields)
    (hn:conDet M B F.s (mom F)≠0):
    (∀R:ℂ→ₗ[ℝ]ℝ,actualCon M B P F R)↔
      metricDr F=solveCon M B F.s (mom F) (rhsCon M B P F):=by
  rw [actual_constraint_iff,true_constraint_solve M B F.s (mom F) _ _ hn]
#print axioms true_con_readout
#print axioms actual_metric_first_order
end AdS5CFT4.Gauge.STULongDual
