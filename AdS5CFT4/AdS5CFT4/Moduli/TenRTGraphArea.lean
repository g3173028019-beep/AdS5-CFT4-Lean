import AdS5CFT4.Moduli.TenRTGraphDensity
import AdS5CFT4.Moduli.D3Newton
/-! Integrated ten-dimensional RT area comparison with actual
five-dimensional graph slices. This is a static spatial graph
sector over the same cutoff domain and specified common boundary
height, not a proof of all ten-dimensional homology or HRT minima. -/
noncomputable section
namespace AdS5CFT4.Moduli.TenRT
open Matrix Finset Real MeasureTheory Set
open scoped Topology BigOperators
abbrev Domain:=Fin 3→ℝ
local instance : IsFiniteMeasure sphereMeasure:=
  inferInstanceAs (IsFiniteMeasure ((volume:Measure D3Transverse).toSphere))

def coordPath(x:Domain)(i:Fin 3)(t:ℝ):Domain:=fun j=>x j+t*(if j=i then 1 else 0)

structure Graph5(U:Set Domain)(b:Domain→ℝ) where
  z:Domain→ℝ
  dz:Domain→P3
  positive:∀x∈U,0<z x
  jet:∀x∈U,∀i,HasDerivAt (fun s=>z (coordPath x i s)) (dz x i) 0
  trace:∀x∈frontier U,z x=b x

/-- Pointwise local unit S5 frames (not a required global smooth
trivialization). The scalar density is the original induced Gram
in each frame. Actual integrability of this density will be stated
for the selected graph. -/
structure Graph10(U:Set Domain)(b:Domain→ℝ) where
  z:Domain→FiveSphere→ℝ
  dz:Domain→FiveSphere→P3
  angular:Domain→FiveSphere→P5
  frame:(ω:FiveSphere)→AngularFrame ω
  positive:∀x∈U,∀ω,0<z x ω
  extJet:∀x∈U,∀ω i,HasDerivAt (fun s=>z (coordPath x i s) ω) (dz x ω i) 0
  angJet:∀x∈U,∀ω i,HasDerivAt (fun s=>z x ((frame ω).curves i s)) (angular x ω i) 0
  trace:∀x∈frontier U,∀ω,z x ω=b x

def slice {U:Set Domain}{b:Domain→ℝ}(G:Graph10 U b)(ω:FiveSphere):Graph5 U b where
  z:=fun x=>G.z x ω
  dz:=fun x=>G.dz x ω
  positive:=fun x hx=>G.positive x hx ω
  jet:=fun x hx i=>G.extJet x hx ω i
  trace:=fun x hx=>G.trace x hx ω

def local5(L:ℝ){U:Set Domain}{b:Domain→ℝ}(P:Graph5 U b)(x:Domain):ℝ:=
  sqrt (graphGram5 L (P.z x) (P.dz x)).det
def local10(L:ℝ){U:Set Domain}{b:Domain→ℝ}(G:Graph10 U b)(x:Domain)(ω:FiveSphere):ℝ:=
  sqrt (graphGram L (G.z x ω) ω (G.frame ω) (G.dz x ω) (G.angular x ω)).det

def area5(L:ℝ){U:Set Domain}{b:Domain→ℝ}(P:Graph5 U b):ℝ:=
  ∫x in U,local5 L P x
def areaSlice10(L:ℝ){U:Set Domain}{b:Domain→ℝ}(G:Graph10 U b)(ω:FiveSphere):ℝ:=
  ∫x in U,local10 L G x ω
def area10(L:ℝ){U:Set Domain}{b:Domain→ℝ}(G:Graph10 U b):ℝ:=
  ∫ω,areaSlice10 L G ω ∂sphereMeasure

theorem measured_point_comparison {L:ℝ}(Lp:0<L){U:Set Domain}{b:Domain→ℝ}
    (G:Graph10 U b){x:Domain}(hx:x∈U)(ω:FiveSphere):
    L^5*local5 L (slice G ω) x≤local10 L G x ω:=by
  unfold local5 local10
  change L^5*sqrt (graphGram5 L (G.z x ω) (G.dz x ω)).det≤_
  rw [actual_area5 Lp (G.positive x hx ω),actual_area10 Lp (G.positive x hx ω)]
  exact area_comparison Lp (G.positive x hx ω) _ _

theorem slice_comparison {L:ℝ}(Lp:0<L){U:Set Domain}(Um:MeasurableSet U){b:Domain→ℝ}
    (G:Graph10 U b)(ω:FiveSphere)
    (i5:IntegrableOn (local5 L (slice G ω)) U)
    (i10:IntegrableOn (fun x=>local10 L G x ω) U):
    L^5*area5 L (slice G ω)≤areaSlice10 L G ω:=by
  unfold area5 areaSlice10
  rw [←integral_const_mul]
  apply integral_mono_ae (i5.const_mul _) i10
  filter_upwards [ae_restrict_mem (μ:=volume) Um] with x hx using measured_point_comparison Lp G hx ω

/-- A five-dimensional reference graph minimizes its own actual area
over the admissible same-cutoff boundary graphs. Each angular slice
of a ten-dimensional competitor is such a graph. Euler equations and
global minimization outside that stated class are not assumed. -/
theorem angular_graph_lower_bound {L:ℝ}(Lp:0<L){U:Set Domain}(Um:MeasurableSet U)
    {b:Domain→ℝ}(reference:Graph5 U b)(G:Graph10 U b)
    (minimizes:∀P:Graph5 U b,IntegrableOn (local5 L P) U→area5 L reference≤area5 L P)
    (i5:∀ω,IntegrableOn (local5 L (slice G ω)) U)
    (i10:∀ω,IntegrableOn (fun x=>local10 L G x ω) U)
    (outer:Integrable (areaSlice10 L G) sphereMeasure):
    π^3*L^5*area5 L reference≤area10 L G:=by
  have lower(ω:FiveSphere):L^5*area5 L reference≤areaSlice10 L G ω:=
    (mul_le_mul_of_nonneg_left (minimizes (slice G ω) (i5 ω)) (by positivity)).trans
      (slice_comparison Lp Um G ω (i5 ω) (i10 ω))
  have h:=integral_mono (integrable_const (μ:=sphereMeasure) (L^5*area5 L reference))
    outer lower
  unfold area10
  rw [integral_const,fiveSphere_area,smul_eq_mul] at h
  simpa [mul_assoc] using h

/-- The actual angle-independent lift has height and external graph
jets inherited from its five-dimensional reference, zero angular
height derivatives. Its local frame may be chosen independently at
each sphere point. -/
def lift {U:Set Domain}{b:Domain→ℝ}(P:Graph5 U b)(E:(ω:FiveSphere)→AngularFrame ω):Graph10 U b where
  z:=fun x _=>P.z x
  dz:=fun x _=>P.dz x
  angular:=fun _ _=>0
  frame:=E
  positive:=fun x hx _=>P.positive x hx
  extJet:=fun x hx _ i=>P.jet x hx i
  angJet:=fun _ _ _ _=>hasDerivAt_const _ _
  trace:=fun x hx _=>P.trace x hx

theorem lifted_slice_area {L:ℝ}(Lp:0<L){U:Set Domain}(Um:MeasurableSet U)
    {b:Domain→ℝ}(P:Graph5 U b)(E:(ω:FiveSphere)→AngularFrame ω)(ω:FiveSphere):
    areaSlice10 L (lift P E) ω=L^5*area5 L P:=by
  unfold areaSlice10 area5
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) Um] with x hx
  change sqrt (graphGram L (P.z x) ω (E ω) (P.dz x) 0).det=L^5*sqrt (graphGram5 L (P.z x) (P.dz x)).det
  rw [actual_area10 Lp (P.positive x hx),actual_area5 Lp (P.positive x hx)]
  exact (area_equality_iff Lp (P.positive x hx) _ _).mpr (by simp)

theorem lifted_area {L:ℝ}(Lp:0<L){U:Set Domain}(Um:MeasurableSet U)
    {b:Domain→ℝ}(P:Graph5 U b)(E:(ω:FiveSphere)→AngularFrame ω):
    area10 L (lift P E)=π^3*L^5*area5 L P:=by
  unfold area10
  simp_rw [lifted_slice_area Lp Um P E]
  rw [integral_const,fiveSphere_area,smul_eq_mul]
  ring

/-- Newton zero-mode reduction was independently proved from the IIB
Einstein-Hilbert kinetic density. Thus actual 10d and 5d normalized
RT entropies agree on the angle-independent lift. -/
theorem entropy_lift {L G10 G5:ℝ}(Lp:0<L)(G10p:0<G10)(G5p:0<G5)
    (EH:EHZeroModeMatches L G10 G5){U:Set Domain}(Um:MeasurableSet U)
    {b:Domain→ℝ}(P:Graph5 U b)(E:(ω:FiveSphere)→AngularFrame ω):
    area10 L (lift P E)/(4*G10)=area5 L P/(4*G5):=by
  rw [lifted_area Lp Um P E,(EHZeroMode_iff_newton Lp G10p G5p).mp EH]
  field_simp [G10p.ne',(show Real.pi^3*L^5≠0 by positivity)] <;>ring

#print axioms angular_graph_lower_bound
#print axioms lifted_area
#print axioms entropy_lift
end AdS5CFT4.Moduli.TenRT
