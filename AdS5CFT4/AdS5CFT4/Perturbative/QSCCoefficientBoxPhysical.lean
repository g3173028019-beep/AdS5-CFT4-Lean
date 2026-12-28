import AdS5CFT4.Perturbative.QSCCoefficientBoxOptimization

/-! A rigorous Galerkin closure criterion for the actual
nonlinear selected Konishi gluing state. For an explicit
compact coefficient box with common R>1 summable
envelope, the genuine full mixed-Q trial family exists;
its exact finite-degree constrained continuum minima
decrease to the actual infinite-degree minimum. Zero
limit is equivalent to an actual selected physical
gluing solution. The existence of a zero limit itself
remains a separate physical/computational problem. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Set Filter
open AdS5CFT4.Perturbative.QSC.Gluing
open scoped PiCountable Topology

variable {glo ghi dlo dhi:ℝ}{M:ℕ  →  ℝ}

theorem physical_box_optimum(g0:0<glo)(d0:4<dlo)(d1:dhi<5)(R:ℝ)(R1:1<R)
    (Major:Summable (fun n => M n*R^n))(G:glo≤ghi)(D:dlo≤dhi)(N:∀n,0≤M n):
    ∃S:ContinuousAnalyticTrials (coefficientLaurentBox (ghi:=ghi) g0 d0 d1 R R1 Major),
      Nonempty (BoxOptimum S.glueFamily.minLoss N):=by
  obtain ⟨S⟩:=coeff_box_family_exists (ghi:=ghi) g0 d0 d1 R R1 Major
  exact ⟨S,coefficient_box_optimum S.glueFamily.minLoss S.glueFamily.minLossCont N (coeff_box_nonempty G D N)⟩

theorem physical_box_zero_iff {g0:0<glo}{d0:4<dlo}{d1:dhi<5}{R:ℝ}{R1:1<R}
    {Major:Summable (fun n => M n*R^n)}{N:∀n,0≤M n}
    (S:ContinuousAnalyticTrials (coefficientLaurentBox (ghi:=ghi) g0 d0 d1 R R1 Major))
    (O:BoxOptimum S.glueFamily.minLoss N):
    Tendsto O.finiteValue atTop (𝓝 0)↔
      ∃p:KonishiCoeffBox glo ghi dlo dhi M,∃a:ℂ,a≠0 ∧ ∀t∈cutInterval p.g,
        analyticTrialCutQ (S.trial p) false t 0=a*analyticTrialCutQ (S.trial p) false (-t) 2 ∧
        analyticTrialCutQ (S.trial p) true t 2=a⁻¹*analyticTrialCutQ (S.trial p) true (-t) 0:=by
  let T:=coefficientLaurentBox (ghi:=ghi) g0 d0 d1 R R1 Major
  have L:=O.finite_tendsto S.glueFamily.minLossCont
  constructor
  · intro H
    have Z:O.fullValue=0:=tendsto_nhds_unique L H
    change S.glueFamily.minLoss O.full=0 at Z
    exact ⟨O.full,(analytic_packet_exact_zero S O.full).mp Z⟩
  · rintro ⟨p,a,N0,A⟩
    have Z:S.glueFamily.minLoss p=0:=(analytic_packet_exact_zero S p).mpr ⟨a,N0,A⟩
    have H:S.glueFamily.minLoss O.full=0:=le_antisymm ((O.fullMin p).trans Z.le)
      (S.glueFamily.minLossNonneg O.full)
    change O.fullValue=0 at H
    rw [H] at L
    exact L

#print axioms physical_box_optimum
#print axioms physical_box_zero_iff
end AdS5CFT4.Perturbative.QSC.MixedQ
