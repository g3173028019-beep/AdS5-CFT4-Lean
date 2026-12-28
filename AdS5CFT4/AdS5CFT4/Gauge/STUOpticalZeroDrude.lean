import AdS5CFT4.Gauge.STUOpticalZeroBoundary
import AdS5CFT4.Gauge.STUIncoherentDrude
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter Finset AdS5CFT4.Moduli.STU
open STURCurrentMode AdS5CFT4.Gauge.FuchsTaylor
open scoped Topology BigOperators

def zeroDrudeRead(Q:Charge)(G:ℝ):End CVec:=(-(((16*Real.pi*G:ℝ):ℂ)⁻¹)) • zeroReadCLM Q
def actualOpticalConductivity{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(G:ℝ)(s:ℂ):End CVec:=
    (-(((16*Real.pi*G:ℝ):ℂ)⁻¹*s⁻¹)) • actualOpticalResponse hp qp temp s

theorem actual_optical_drude_limit{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(G:ℝ):
    Tendsto (fun s:ℂ=>s • actualOpticalConductivity hp qp temp G s) (𝓝[{z:ℂ|0<z.re}] 0) (𝓝 (zeroDrudeRead Q G)):=by
  have L:=(actual_optical_zero_boundary hp qp temp).const_smul (-(((16*Real.pi*G:ℝ):ℂ)⁻¹))
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with s (hs:0<s.re)
  have sn:s≠0:=by intro e;rw [e,Complex.zero_re] at hs;exact (lt_irrefl _ hs)
  unfold actualOpticalConductivity
  rw [smul_smul]
  have H:s*(-(((16*Real.pi*G:ℝ):ℂ)⁻¹*s⁻¹))= -(((16*Real.pi*G:ℝ):ℂ)⁻¹):=by field_simp [sn] <;>ring
  rw [H]

theorem zero_drude_entry(Q:Charge)(G:ℝ)(i j:Fin 3):(zeroDrudeRead Q G (optUnit j)) i=(STUIncoherent.drude Q G i j:ℂ):=by
  have O:overlapC Q (optUnit j)=(sqrt (Q j):ℂ):=by unfold overlapC optUnit;simp [Pi.single_apply,eq_comm]
  change (-(((16*Real.pi*G:ℝ):ℂ)⁻¹))*zeroRead Q (optUnit j) i=_
  unfold zeroRead STUIncoherent.drude
  rw [O]
  push_cast;ring

theorem actual_retarded_drude_weight{Q:Charge}{h G:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(gp:0<G):
    Tendsto (fun s:ℂ=>s • actualOpticalConductivity hp qp temp G s) (𝓝[{z:ℂ|0<z.re}] 0) (𝓝 (zeroDrudeRead Q G))∧
      ∀i j:Fin 3,(zeroDrudeRead Q G (optUnit j)) i=
        (boundaryDensity Q 1 G h i*boundaryDensity Q 1 G h j/(4*common 1 G*stateEnergy Q 1 h/3):ℝ):=by
  refine ⟨actual_optical_drude_limit hp qp temp G,?_⟩
  intro i j
  exact (zero_drude_entry Q G i j).trans (congrArg Complex.ofReal (STUIncoherent.drude_weight_match gp hp qp i j))
#print axioms actual_optical_drude_limit
#print axioms actual_retarded_drude_weight
end AdS5CFT4.Gauge.STUOpticalAll
