import AdS5CFT4.Localization.DefectSU2AreaCharacteristic
/-! Full actual complex derivatives of the SU(2) area measure, then
real area derivatives including the i^n normalization. The latter
are the derivatives of the original real-area finite-rank loop, not
merely a matching of even formal power series. -/
noncomputable section
open Complex MeasureTheory ProbabilityTheory Set
namespace AdS5CFT4.Localization.DefectSU2Measure
open SphereComplexGaussian DefectFiniteLoop

def jetC(z:ℝ)(n:ℕ)(w:ℂ):ℂ:=(scale z:ℂ)^n*((z:ℂ)/2*iteratedDeriv n atom (w*(scale z:ℂ))+iteratedDeriv (n+2) atom (w*(scale z:ℂ)))/(1+(z:ℂ)/2)
theorem atom_jet_D(n:ℕ)(q:ℂ):HasDerivAt (iteratedDeriv n atom) (iteratedDeriv (n+1) atom q) q:=by
  have H:q.re∈interior (integrableExpSet (id:ℝ→ℝ) stdGaussian):=by simp
  rw [atom_deriv]
  exact hasDerivAt_iteratedDeriv_complexMGF H n
theorem jetC_D(z:ℝ)(n:ℕ)(w:ℂ):HasDerivAt (jetC z n) (jetC z (n+1) w) w:=by
  have D:HasDerivAt (fun w:ℂ↦w*(scale z:ℂ)) (scale z:ℂ) w:=by simpa using (hasDerivAt_id' w).mul_const (scale z:ℂ)
  have A:=(atom_jet_D n (w*(scale z:ℂ))).comp w D
  have B:=(atom_jet_D (n+2) (w*(scale z:ℂ))).comp w D
  convert (((((A.const_mul ((z:ℂ)/2)).add B).const_mul ((scale z:ℂ)^n))).div_const (1+(z:ℂ)/2)) using 1
  · rfl
  · unfold jetC
    simp only [pow_succ,show n+2+1=n+1+2 by omega]
    ring
theorem jetC_actual(z:ℝ)(n:ℕ)(w:ℂ):
    jetC z n w=∫x:ℝ,((scale z*x:ℝ):ℂ)^n*Complex.exp (w*(scale z*x:ℝ))*(weight z x:ℝ) ∂stdGaussian:=by
  let q:ℂ:=w*(scale z:ℂ)
  have E(x:ℝ):((scale z*x:ℝ):ℂ)^n*Complex.exp (w*(scale z*x:ℝ))*(weight z x:ℝ)=
    (scale z:ℂ)^n*(((z:ℂ)/2)*((x:ℂ)^n*Complex.exp (q*x))+(x:ℂ)^(n+2)*Complex.exp (q*x))/(1+(z:ℂ)/2):=by
    unfold weight q
    push_cast
    rw [mul_pow,pow_add,show w*((scale z:ℂ)*(x:ℂ))=w*(scale z:ℂ)*(x:ℂ) by ring]
    ring
  simp_rw [E,integral_div,integral_const_mul,integral_add ((atom_i q n).const_mul _) (atom_i q (n+2)),integral_const_mul]
  rw [←atom_deriv,←atom_deriv];rfl
theorem source_zero(z:ℝ):jetC z 0=actualSource z:=by
  funext w;rw [jetC_actual];simp [actualSource]
def phase:ℂ:=Complex.I/(2*(Real.pi:ℂ))
def areaJet(z:ℝ)(n:ℕ)(a:ℝ):ℂ:=phase^n*jetC z n (phase*a)
theorem areaJet_D(z:ℝ)(n:ℕ)(a:ℝ):HasDerivAt (areaJet z n) (areaJet z (n+1) a) a:=by
  have D:HasDerivAt (fun w:ℂ↦phase*w) phase (a:ℂ):=by simpa using (hasDerivAt_id' (a:ℂ)).const_mul phase
  have A:=((jetC_D z n (phase*a)).comp (a:ℂ) D).comp_ofReal.const_mul (phase^n)
  convert A using 1
  · rfl
  · unfold areaJet;rw [pow_succ];ring
theorem areaJet_zero{z:ℝ}(Z:0<z)(a:ℝ):
    areaJet z 0 a=(DefectFiniteArea.area 2 z a/W 2 0 z:ℝ):=by
  unfold areaJet
  rw [pow_zero,one_mul,source_zero,show phase*(a:ℂ)=Complex.I*(a:ℂ)/(2*(Real.pi:ℂ)) by unfold phase;ring,area_source Z]
theorem area_all_jets{z:ℝ}(Z:0<z)(n:ℕ):
    iteratedDeriv n (fun a:ℝ↦((DefectFiniteArea.area 2 z a/W 2 0 z:ℝ):ℂ))=areaJet z n:=by
  induction n with
  | zero => simp only [iteratedDeriv_zero];exact funext (fun a↦(areaJet_zero Z a).symm)
  | succ n ih => rw [iteratedDeriv_succ,ih];exact funext (fun a↦(areaJet_D z n a).deriv)
theorem measured_area_jets{z:ℝ}(Z:0<z)(n:ℕ):
    iteratedDeriv n (fun a:ℝ↦((DefectFiniteArea.area 2 z a/W 2 0 z:ℝ):ℂ)) 0=
      phase^n*((∫x:ℝ,(scale z*x)^n*weight z x ∂stdGaussian:ℝ):ℂ):=by
  rw [area_all_jets Z]
  unfold areaJet;rw [Complex.ofReal_zero,mul_zero,jetC_actual]
  congr 1
  have E:(∫x:ℝ,(((scale z*x)^n*weight z x:ℝ):ℂ) ∂stdGaussian)=((∫x:ℝ,(scale z*x)^n*weight z x ∂stdGaussian:ℝ):ℂ):=integral_ofReal
  rw [←E]
  apply integral_congr_ae
  filter_upwards with x
  push_cast;simp
#print axioms measured_area_jets
end AdS5CFT4.Localization.DefectSU2Measure
