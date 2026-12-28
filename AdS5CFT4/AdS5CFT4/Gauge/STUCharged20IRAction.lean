import AdS5CFT4.Gauge.STUCharged20IRMass
import AdS5CFT4.Gauge.RNScalarHardy
/-! Genuine electrostatic source in the scaled extremal throat and
coordinate action of the selected charged scalar. The Lorentzian
time inverse metric is negative, producing the electric reduction
of the BF mass. This is not a test with an assigned external charge. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUCharged20
open Real Filter Set Matrix MeasureTheory AdS5CFT4.Moduli.STU AdS5CFT4.Gauge.STURCurrentIR
open AdS5CFT4.Gauge.STUHelicalBF (Xphys Ephys X_positive)
open scoped Topology Interval BigOperators

theorem actual_throat_A {Q:Charge}{h ρ:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(rp:0<ρ)(i:Fin 3):
    Tendsto (fun e=>timeScale Q h*A0 Q (horizonM Q h) 1 h i (h+e*ρ)/e)
      (𝓝[>] (0:ℝ)) (𝓝 (radius2 Q h*Ephys Q h i*ρ)):=by
  let coef:ℝ→ℝ:=fun e=>timeScale Q h*sqrt (horizonM Q h*Q i)*ρ*(2*h+e*ρ)/
      (B Q h i*B Q (h+e*ρ) i)
  have C:ContinuousAt coef 0:=by
    unfold coef
    apply (show Continuous fun e:ℝ=>timeScale Q h*sqrt (horizonM Q h*Q i)*ρ*(2*h+e*ρ) from by fun_prop).continuousAt.div
      (show Continuous (fun e:ℝ=>B Q h i*B Q (h+e*ρ) i) from by unfold B;fun_prop).continuousAt
    simp only [zero_mul,add_zero]
    exact mul_ne_zero (Bpos hp qp i).ne' (Bpos hp qp i).ne'
  have V:coef 0=radius2 Q h*Ephys Q h i*ρ:=by
    unfold coef Ephys radius2 timeScale ED w
    norm_num
    field_simp [(c0_positive Q hp).ne',(f2_positive hp qp).ne',(Bpos hp qp i).ne'] <;>ring
  rw [←V]
  apply (C.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with e (ep:0<e)
  have A:0<h+e*ρ:=by positivity
  unfold coef A0 w
  unfold B
  have N0:h^2+Q i≠0:=(Bpos hp qp i).ne'
  have N1:(h+e*ρ)^2+Q i≠0:=(Bpos A qp i).ne'
  norm_num
  have W:(h^2+Q i)⁻¹-((h+e*ρ)^2+Q i)⁻¹=
      e*ρ*(2*h+e*ρ)/((h^2+Q i)*((h+e*ρ)^2+Q i)):=by
    field_simp [N0,N1] <;>ring
  rw [W]
  field_simp [ep.ne'] <;>ring

/-- A_tau component in the regular horizon gauge, after the actual
metric and electrostatic source scaling. -/
def throatA(Q:Charge)(h ρ:ℝ):Vec:=fun j=>radius2 Q h*Ephys Q h j*ρ

def kin(X A:Vec)(i:Fin 3)(s t ds dt:ℝ):ℝ:=
  ((bkgInv X*(fluct X i ds dt+(F A*fluct X i s t-fluct X i s t*F A)))^2).trace/4

/-- Twice the static Lorentzian energy/action sign, with positive
constant spectator volume omitted. The inverse AdS2 metric
and its absolute determinant are the original R² throat values. -/
def original_static(Q:Charge)(h:ℝ)(i:Fin 3)(ρ f df:ℝ):ℝ:=
  2*radius2 Q h*(
    ρ^2/radius2 Q h*kin (Xphys Q h) (fun _=>0) i f 0 df 0+
    (-1/(radius2 Q h*ρ^2))*kin (Xphys Q h) (throatA Q h ρ) i f 0 0 0+
    mass2 (Xphys Q h) i*f^2/2)

theorem original_static_density {Q:Charge}{h ρ:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(rp:0<ρ)
    (i:Fin 3)(f df:ℝ):
    original_static Q h i ρ f df=ρ^2*df^2+effective Q h i*f^2:=by
  unfold original_static kin throatA effective
  rw [actual_kinetic (Xphys Q h) _ _ _ _ _ _ (X_positive hp qp),
      actual_kinetic (Xphys Q h) _ _ _ _ _ _ (X_positive hp qp)]
  norm_num
  field_simp [(radius_positive hp qp).ne',rp.ne'] <;>ring

theorem two_BF_log_packets {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(ext:extremal Q h):
    ∃i j:Fin 3,i≠j ∧
      (∫s in (0:ℝ)..1,AdS5CFT4.Gauge.RNScalar.logEnergyDensity (effective Q h i+1/4) 7 s)<0 ∧
      (∫s in (0:ℝ)..1,AdS5CFT4.Gauge.RNScalar.logEnergyDensity (effective Q h j+1/4) 7 s)<0:=by
  obtain ⟨i,j,N,I,J⟩:=two_scalar_planes_BF hp qp ext
  refine ⟨i,j,N,?_,?_⟩
  · exact AdS5CFT4.Gauge.RNScalar.BF_violating_negative (by norm_num) (by norm_num;linarith)
  · exact AdS5CFT4.Gauge.RNScalar.BF_violating_negative (by norm_num) (by norm_num;linarith)

#print axioms actual_throat_A
#print axioms original_static_density
#print axioms two_BF_log_packets
end AdS5CFT4.Gauge.STUCharged20
