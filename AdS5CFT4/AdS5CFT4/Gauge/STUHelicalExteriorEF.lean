import AdS5CFT4.Gauge.STUHelicalExteriorCompact
/-! Actual common EF transform of the physical compact four-field
equations. The metric dual and Maxwell fields share black(u);
their kinetic weights differ. The potential is linear homogeneous
with arbitrary unequal charges, hence the common phase passes
through all CS and metric cross terms. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUHelicalExterior
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open scoped Topology ComplexConjugate BigOperators
theorem overlap_phase(D:Data)(z:ℂ)(a:CVec):
    overlapC D (fun i=>z*a i)=z*overlapC D a:=by unfold overlapC;norm_num [Fin.sum_univ_three];ring
theorem force_phase(D:Data)(k:ℝ)(z:ℂ)(U:Four)(i:Fin 4):
    force D k (fun i=>z*U i) i=z*force D k U i:=by
  cases i using Fin.cases with
  | zero =>
    simp only [force,Fin.cases_zero,potMetricC,chargeDifference,matter]
    unfold overlapC matter
    norm_num [Fin.sum_univ_three]
    ring
  | succ j =>
    simp only [force,Fin.cases_succ,potMatterC,chargeDifference,matter]
    unfold overlapC matter
    norm_num [Fin.sum_univ_three]
    norm_num [Fin.sum_univ_three]
    ring
def efMom(Q:Charge)(h:ℝ)(s:ℂ)(a da:ℝ→Four)(u:ℝ)(i:Fin 4):ℂ:=
  (compactK Q h u i:ℝ)*da u i-s*(alpha Q h u i:ℝ)*a u i
structure EFMode(Q:Charge)(h:ℝ)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(k:ℝ)(s:ℂ) where
  a : ℝ→Four
  da : ℝ→Four
  aj : ∀u∈ex,∀i,HasDerivAt (fun t=>a t i) (da u i) u
  pj : ∀u∈ex,∀i,HasDerivAt (fun t=>efMom Q h s a da t i)
    (s*(alpha Q h u i:ℝ)*da u i+(jac h u:ℝ)*force (profile Q h hp qp temp u) k (a u) i) u
def canonical(Q:Charge)(h:ℝ)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){k:ℝ}{s:ℂ}
    (m:EFMode Q h hp qp temp k s):
    Canonical (physicalCoeff Q h hp qp temp) k s where
  U:=fun u i=>STURCurrentMode.multiplier Q h s u*m.a u i
  J:=fun u i=>STURCurrentMode.multiplier Q h s u*efMom Q h s m.a m.da u i
  uj:=by
    intro u hu i
    have B:=STURCurrentMode.black_positive hp qp temp ⟨hu.1.le,hu.2⟩
    have A:=alpha_pos Q h hp qp hu i
    apply ((STURCurrentMode.multiplier_jet hp qp temp s hu).fun_mul (m.aj u hu i)).congr_deriv
    change _=((compactK Q h u i:ℝ):ℂ)⁻¹*(STURCurrentMode.multiplier Q h s u*efMom Q h s m.a m.da u i)
    unfold efMom compactK black
    push_cast
    field_simp [ofReal_ne_zero.mpr A.ne',ofReal_ne_zero.mpr B.ne'];ring
  jj:=by
    intro u hu i
    have B:=STURCurrentMode.black_positive hp qp temp ⟨hu.1.le,hu.2⟩
    apply ((STURCurrentMode.multiplier_jet hp qp temp s hu).fun_mul (m.pj u hu i)).congr_deriv
    change _=(compactW Q h u i:ℝ)*s^2*(STURCurrentMode.multiplier Q h s u*m.a u i)+
      (jac h u:ℝ)*force (profile Q h hp qp temp u) k (fun j=>STURCurrentMode.multiplier Q h s u*m.a u j) i
    rw [force_phase]
    unfold efMom compactK compactW black
    push_cast
    field_simp [ofReal_ne_zero.mpr B.ne'];ring
#print axioms canonical
end AdS5CFT4.Gauge.STUHelicalExterior
