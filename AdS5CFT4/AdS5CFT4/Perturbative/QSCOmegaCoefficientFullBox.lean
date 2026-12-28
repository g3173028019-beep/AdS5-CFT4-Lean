import AdS5CFT4.Perturbative.QSCOmegaFamilyPhysicalExact
import AdS5CFT4.Perturbative.QSCCoefficientBoxOptimization

/-! At a genuinely fixed finite real coupling, there is a concrete
compact infinite-dimensional Laurent coefficient class, with a
summable common analytic radius envelope R>1 and strict charge
window 4<Δ_low≤Δ≤Δ_high<5. The actual finite Laurent
continuum objectives converge monotonically to the full optimum
in this class; a zero limit is precisely an exact full physical
Qω solution in this class. No zero limit is assumed to occur. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Set Filter
open scoped PiCountable Topology Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false

variable {g dlo dhi:ℝ}{M:ℕ→ℝ}

theorem coeff_box_fixed_g(p:KonishiCoeffBox g g dlo dhi M):p.g=g:=
  le_antisymm p.1.property.2 p.1.property.1

theorem full_physical_box_optimum(G:0<g)(d0:4<dlo)(d1:dhi<5)(R:ℝ)(R1:1<R)
    (Major:Summable (fun n=>M n*R^n))(D:dlo≤dhi)(N:∀n,0≤M n):
    ∃B:BuiltAnalyticTrials (coefficientLaurentBox (ghi:=g) G d0 d1 R R1 Major),
      Nonempty (BoxOptimum (B.familyObjective g) N):=by
  obtain ⟨B⟩:=built_analytic_exists (coefficientLaurentBox (ghi:=g) G d0 d1 R R1 Major)
  exact ⟨B,coefficient_box_optimum (B.familyObjective g) (B.familyObjective_cont g G) N
    (coeff_box_nonempty le_rfl D N)⟩

theorem full_physical_box_zero_iff {G:0<g}{d0:4<dlo}{d1:dhi<5}{R:ℝ}{R1:1<R}
    {Major:Summable (fun n=>M n*R^n)}{N:∀n,0≤M n}
    (B:BuiltAnalyticTrials (coefficientLaurentBox (ghi:=g) G d0 d1 R R1 Major))
    (O:BoxOptimum (B.familyObjective g) N):
    Tendsto O.finiteValue atTop (𝓝 0)↔∃p:KonishiCoeffBox g g dlo dhi M,B.familyExact g p:=by
  have F(p:KonishiCoeffBox g g dlo dhi M):
      (coefficientLaurentBox (ghi:=g) G d0 d1 R R1 Major).g p=g:=coeff_box_fixed_g p
  have L:=O.finite_tendsto (B.familyObjective_cont g G)
  constructor
  · intro H
    have Z:O.fullValue=0:=tendsto_nhds_unique L H
    exact ⟨O.full,(B.familyExact_iff g G F O.full).mpr Z⟩
  · rintro ⟨p,H⟩
    have Z:B.familyObjective g p=0:=(B.familyExact_iff g G F p).mp H
    have E:B.familyObjective g O.full=0:=le_antisymm ((O.fullMin p).trans Z.le)
      (B.familyObjective_nonneg g O.full)
    change O.fullValue=0 at E
    rw [E] at L
    exact L

#print axioms full_physical_box_optimum
#print axioms full_physical_box_zero_iff
end AdS5CFT4.Perturbative.QSC.MixedQ
