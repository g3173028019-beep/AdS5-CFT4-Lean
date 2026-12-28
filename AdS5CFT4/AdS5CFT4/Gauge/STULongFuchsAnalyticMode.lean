import AdS5CFT4.Gauge.STULongFuchsPhysicalResidue
import AdS5CFT4.Gauge.FuchsTaylorSolution
/-! Analytic regular singular solution of the actual full
unequal-R-charge longitudinal state, from six freely specified
matter horizon values. The convergent Taylor construction and
true residue invertibility are both separately kernel checked. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex AdS5CFT4.Moduli.STU
open AdS5CFT4.Gauge.FuchsTaylor
theorem actual_analytic_horizon_mode{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)
    {s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)(a:Fin 6→ℂ):
    ∃y dy:ℝ→State15,AnalyticAt ℝ y 0∧y 0=physicalSeed Q h s (k:ℂ) a∧∃δ>0,
      ∀x:ℝ,0<x→x<δ→HasDerivAt y (dy x) x∧
      x • dy x=physicalFuchs Q h s (k:ℂ) (h+x) (y x):=by
  obtain ⟨y,dy,H,V,δ,δp,E⟩:=actual_fuchs_analytic_solution
    (fuchs_operator_analytic hp qp temp hs hk) (physical_shift_unit hp qp temp hs hk)
    (physicalSeed Q h s (k:ℂ) a) (physical_seed_in_kernel hp qp temp hs hk a)
  refine ⟨y,dy,H,V,δ,δp,?_⟩
  intro x xp xδ
  have J:=E x (by simpa [Real.norm_eq_abs,abs_of_pos xp] using xδ)
  refine ⟨J.1,?_⟩
  rw [←actual_fuchs_operator_ext hp (by linarith: h<h+x) qp temp hs hk]
  exact J.2
#print axioms actual_analytic_horizon_mode
end AdS5CFT4.Gauge.STULongDual
