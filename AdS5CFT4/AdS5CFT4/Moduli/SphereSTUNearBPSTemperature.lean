import AdS5CFT4.Moduli.SphereSTUNearBPSFixedQ
/-! The true fixed-charge entropy slope is the independent horizon
inverse temperature divided by L. This isolates a factor 3/2 in the
reference-parameter slope, and relates the physical slope to the
actual gray superstar filling used in hep-th/0411001 eq.74. -/
noncomputable section
namespace AdS5CFT4.Moduli.SphereSTUOne
open Real Filter Set
open scoped Topology

def physicalSlope(L q:ℝ):ℝ:=2*Real.pi*sqrt q/(L*(1+q/L^2))
def referenceSlope(L q:ℝ):ℝ:=(4*Real.pi/3)*sqrt q/(L*(1+q/L^2))
def filling(L q:ℝ):ℝ:=1/(1+q/L^2)

theorem slope_factor{L q:ℝ}(Lp:0<L)(qp:0<q):
    physicalSlope L q=(3/2)*referenceSlope L q ∧
    referenceSlope L q<physicalSlope L q:=by
  have E:physicalSlope L q=(3/2)*referenceSlope L q:=by
    unfold physicalSlope referenceSlope;ring
  have R:0<referenceSlope L q:=by unfold referenceSlope;positivity
  constructor
  · exact E
  · linarith

theorem grey_factor{L q:ℝ}(Lp:0<L)(qp:0<q):
    physicalSlope L q=2*Real.pi*sqrt (filling L q*(1-filling L q)):=by
  have D:0<1+q/L^2:=by positivity
  have E:filling L q*(1-filling L q)=(sqrt q/(L*(1+q/L^2)))^2:=by
    unfold filling
    field_simp [Lp.ne',D.ne']
    rw [sq_sqrt qp.le]
    <;>ring
  unfold physicalSlope
  rw [E,sqrt_sq (by positivity)]
  ring

theorem physical_inverse_temperature_path {L q:ℝ}(Lp:0<L)(qp:0<q)
    (Q:ℝ→ℝ)(QC:Tendsto Q (𝓝[>] (0:ℝ)) (𝓝 q))
    (pos:∀ᶠ h in 𝓝[>] (0:ℝ),0<Q h):
    Tendsto (fun h=>(L*temperature L h (Q h))⁻¹)
       (𝓝[>] (0:ℝ)) (𝓝 (physicalSlope L q)):=by
  have H:Tendsto (fun h:ℝ=>h) (𝓝[>] (0:ℝ)) (𝓝 0):=nhdsWithin_le_nhds
  have C:ContinuousAt
      (fun s:ℝ×ℝ=>2*Real.pi*sqrt (s.1^2+s.2)/(L*(1+(2*s.1^2+s.2)/L^2))) (0,q):=by
    have D:L*(1+(2*(0:ℝ)^2+q)/L^2)≠0:=by positivity
    fun_prop (disch:=exact D)
  have T:=C.tendsto.comp (H.prodMk_nhds QC)
  change Tendsto (fun h=>2*Real.pi*sqrt (h^2+Q h)/(L*(1+(2*h^2+Q h)/L^2))) _
     (𝓝 (2*Real.pi*sqrt ((0:ℝ)^2+q)/(L*(1+(2*(0:ℝ)^2+q)/L^2)))) at T
  simp only [zero_pow (by decide : 2≠0),mul_zero,zero_add] at T
  unfold physicalSlope
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),pos] with h hp qP
  change 0<h at hp
  rw [temperature_sqrt Lp hp qP.le]
  field_simp [Lp.ne',pi_ne_zero,(sqrt_pos.mpr (show 0<h^2+Q h by positivity)).ne',
    show 1+(2*h^2+Q h)/L^2≠0 by positivity]
  <;>ring

theorem physical_fixed_charge_entropy_temperature {G L A:ℝ}(Gp:0<G)(Lp:0<L)(Ap:0<A):
    Tendsto (fun h=>entropy G h (fixedFluxParameter L A h)/
      physicalGap G L h (fixedFluxParameter L A h)-(L*temperature L h (fixedFluxParameter L A h))⁻¹)
      (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have T:=
    physical_inverse_temperature_path Lp Ap _ (fixedFluxParameter_limit Lp Ap)
      (.of_forall fun _=>fixedFluxParameter_pos Lp Ap)
  have E:=(fixed_physical_flux_thermodynamics Gp Lp Ap).2.1
  have D:=E.sub T
  simpa [physicalSlope] using D

#print axioms slope_factor
#print axioms grey_factor
#print axioms physical_fixed_charge_entropy_temperature
end AdS5CFT4.Moduli.SphereSTUOne
