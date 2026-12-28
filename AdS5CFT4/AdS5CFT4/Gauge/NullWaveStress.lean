import AdS5CFT4.Gauge.NullWaveEinstein
/-! Actual regulated FG Brown–York stress. The outward unit
normal is −z/L ∂z. Intrinsic cutoff curvature is zero because
all induced components are independent of the boundary coordinates.
The same sign/counterterm convention as the independently checked
planar black brane (−K+(Ktrace−3/L)h) yields the physical null
stress T₊₊=μL³/(4πG₅), not an externally assigned FG coefficient. -/
noncomputable section
namespace AdS5CFT4.Gauge.NullWave
open Filter Set Real
open scoped Topology
def inject (i:Fin 4):I:=i.succ
def cutoffMetric (L μ z:ℝ)(a b:Fin 4):ℝ:=metric L μ z (inject a) (inject b)
def cutoffInverse (L μ z:ℝ)(a b:Fin 4):ℝ:=inverse L μ z (inject a) (inject b)
theorem cutoff_inv {L μ z:ℝ}(lp:0<L)(zp:0<z)(a b:Fin 4):
    (∑k:Fin 4,cutoffMetric L μ z a k*cutoffInverse L μ z k b)=
      if a=b then 1 else 0:=by
  fin_cases a <;>fin_cases b <;>norm_num [Fin.sum_univ_succ,cutoffMetric,cutoffInverse,inject,metric,inverse,eta,delta] <;>
    field_simp [lp.ne',zp.ne'] <;>ring
def normal (L z:ℝ)(a:I):ℝ:= -z/L*delta a 0
def conormal (L μ z:ℝ)(a:I):ℝ:=∑b:I,metric L μ z a b*normal L z b
theorem normal_lower {L μ z:ℝ}(lp:0<L)(zp:0<z)(a:I):
    conormal L μ z a= -L/z*delta a 0:=by
  fin_cases a <;>norm_num [Fin.sum_univ_succ,conormal,normal,metric,eta,delta] <;>
    field_simp [lp.ne',zp.ne'] <;>ring
theorem normal_unit {L μ z:ℝ}(lp:0<L)(zp:0<z):
    (∑a:I,normal L z a*conormal L μ z a)=1:=by
  simp_rw [normal_lower lp zp]
  norm_num [Fin.sum_univ_succ,normal,delta]
  field_simp [lp.ne',zp.ne']
def actualK (L μ z:ℝ)(a b:Fin 4):ℝ:=
  -(∑k:I,actualConnection L μ z k (inject a) (inject b)*conormal L μ z k)
theorem k_table {L μ z:ℝ}(lp:0<L)(zp:0<z)(a b:Fin 4):
    actualK L μ z a b=cutoffMetric L μ z a b/L-
      2*μ*L*z^2*delta (inject a) 1*delta (inject b) 1:=by
  unfold actualK
  simp_rw [normal_lower lp zp,actual_connection lp zp]
  fin_cases a <;>fin_cases b <;>norm_num [Fin.sum_univ_succ,coeff,cutoffMetric,inject,metric,eta,delta] <;>
    field_simp [lp.ne',zp.ne'] <;>ring
def traceK (L μ z:ℝ):ℝ:=∑a:Fin 4,∑b:Fin 4,cutoffInverse L μ z a b*actualK L μ z a b
theorem actual_traceK {L μ z:ℝ}(lp:0<L)(zp:0<z):traceK L μ z=4/L:=by
  unfold traceK
  simp_rw [k_table lp zp]
  norm_num [Fin.sum_univ_succ,cutoffMetric,cutoffInverse,inject,metric,inverse,eta,delta]
  field_simp [lp.ne',zp.ne'] <;>ring
def intrinsicGamma (L μ z:ℝ)(k a b:Fin 4):ℝ:=
  (∑j:Fin 4,cutoffInverse L μ z k j*
    (deriv (fun _:ℝ=>cutoffMetric L μ z j b) 0+
      deriv (fun _:ℝ=>cutoffMetric L μ z j a) 0-
      deriv (fun _:ℝ=>cutoffMetric L μ z a b) 0))/2
theorem intrinsic_flat (L μ z:ℝ)(k a b:Fin 4):intrinsicGamma L μ z k a b=0:=by
  unfold intrinsicGamma
  simp
def stress (L μ G z:ℝ)(a b:Fin 4):ℝ:=
  L^2/z^2*(-actualK L μ z a b+(traceK L μ z-3/L)*cutoffMetric L μ z a b)/(8*Real.pi*G)
theorem actual_stress {L μ G z:ℝ}(lp:0<L)(gp:0<G)(zp:0<z)(a b:Fin 4):
    stress L μ G z a b=μ*L^3/(4*Real.pi*G)*delta (inject a) 1*delta (inject b) 1:=by
  unfold stress
  rw [actual_traceK lp zp,k_table lp zp]
  field_simp [lp.ne',gp.ne',zp.ne',pi_ne_zero] <;>ring
theorem physical_null_stress {L μ G:ℝ}(lp:0<L)(gp:0<G):
    Tendsto (fun z=>stress L μ G z 0 0) (𝓝[>] (0:ℝ)) (𝓝 (μ*L^3/(4*Real.pi*G))) :=by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [actual_stress lp gp hz]
  norm_num [inject,delta]
#print axioms actual_stress
#print axioms physical_null_stress
end AdS5CFT4.Gauge.NullWave
