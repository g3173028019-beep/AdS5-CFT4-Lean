import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.MetricSpace.UniformConvergence

/-! Remove the common finite initial shift of an
actual numerical sequence and identify its unique
uniform compact limit by the genuine pointwise limit. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Filter Set Metric
open scoped Topology

theorem uniform_subtype_lim {X Y:Type*} [PseudoMetricSpace Y] [T2Space Y] [Nonempty Y]
    (K:Set X)(F:ℕ→X→Y)(Q:K→Y)(m:ℕ)
    (U:TendstoUniformly (fun n (x:K)=>F (m+n) x) Q atTop):
    TendstoUniformlyOn F (fun u=>Filter.limUnder atTop (fun n=>F n u)) atTop K:=by
  have V:TendstoUniformly (fun n (x:K)=>F n x) Q atTop:=by
    rw [Metric.tendstoUniformly_iff] at U ⊢
    intro ε ε0
    obtain ⟨N,H⟩:=eventually_atTop.mp (U ε ε0)
    refine eventually_atTop.mpr ⟨m+N,?_⟩
    intro n J x
    have A:=H (n-m) (by omega) x
    rwa [show m+(n-m)=n by omega] at A
  have H(x:K):Filter.limUnder atTop (fun n=>F n x)=Q x:=
    (V.tendsto_at x).limUnder_eq
  rw [Metric.tendstoUniformlyOn_iff]
  rw [Metric.tendstoUniformly_iff] at V
  intro ε ε0
  filter_upwards [V ε ε0] with n N u U
  rw [show (Filter.limUnder atTop (fun n=>F n u))=Q ⟨u,U⟩ from H ⟨u,U⟩]
  exact N ⟨u,U⟩

#print axioms uniform_subtype_lim
end AdS5CFT4.Perturbative.QSC.MixedQ
