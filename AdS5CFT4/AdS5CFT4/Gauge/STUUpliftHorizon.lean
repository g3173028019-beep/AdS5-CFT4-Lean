import AdS5CFT4.Gauge.STUShockFactor
import AdS5CFT4.Moduli.STUBoundaryReadout
import AdS5CFT4.Moduli.STUAngleKK
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! Original U(1)^3 S5 uplift (Cvetic et al hep-th/9903214v2
Eqs.(2.1),(2.20),(2.22)) in true boundary nonrotating angles.
The nonlinear ten-dimensional ansatz is a physical input; the five
dimensional unequal-charge EF fields were independently checked.
This leaf proves actual horizon generator and its normal one-form,
not the entire ten-dimensional field equations. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUUplift
open Real Matrix Filter Set AdS5CFT4.Moduli.STU
open scoped Topology BigOperators
def scalarX(Q:Charge)(r:ℝ)(i:Fin 3):ℝ:=rootP Q r^2/B Q r i
def delta(Q:Charge)(r:ℝ)(μ:Charge):ℝ:=∑i:Fin 3,scalarX Q r i*μ i^2
def omega(Q:Charge)(L h:ℝ)(i:Fin 3):ℝ:=boundaryChem Q L h i
def nonrotGauge(Q:Charge)(L h r:ℝ)(i:Fin 3):ℝ:=
  A0 Q (horizonM Q h) L h i r/L-omega Q L h i
theorem scalar_pos {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(i:Fin 3):
    0<scalarX Q r i:=by unfold scalarX;positivity [root_pos Q r,Bpos rp qp i]
theorem scalar_product {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i):
    ∏i:Fin 3,scalarX Q r i=1:=by
  simp only [Fin.prod_univ_three,scalarX]
  field_simp [(Bpos rp qp 0).ne',(Bpos rp qp 1).ne',(Bpos rp qp 2).ne']
  rw [root_six rp qp]
  unfold P;ring
theorem delta_pos {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i){μ:Charge}(unit:∑i:Fin 3,μ i^2=1):
    0<delta Q r μ:=by
  have A:∃i:Fin 3,μ i≠0:=by
    by_contra H
    push_neg at H
    simp [H] at unit
  obtain ⟨i,hi⟩:=A
  unfold delta
  apply Finset.sum_pos' (fun j _=>mul_nonneg (scalar_pos rp qp j).le (sq_nonneg _))
  exact ⟨i,Finset.mem_univ _,mul_pos (scalar_pos rp qp i) (sq_pos_of_ne_zero hi)⟩
theorem actual_boundary_nonrotating {Q:Charge}{L h:ℝ}(lp:0<L)(hp:0<h)(qp:∀i,0≤Q i)(i:Fin 3):
    Tendsto (fun r=>nonrotGauge Q L h r i) atTop (𝓝 0):=by
  have H:=(actual_boundary_chem lp hp qp i).sub_const (omega Q L h i)
  simpa [nonrotGauge,omega] using H
theorem horizon_connection(Q:Charge)(L h:ℝ)(i:Fin 3):
    nonrotGauge Q L h h i= -omega Q L h i:=by
  unfold nonrotGauge
  rw [horizon_gauge,zero_div,zero_sub]
/- New angular coordinates ϕ=φ+Ωv, so dφ+A/L dv =
dϕ+(A/L−Ω)dv, and the horizon generator has angular rate Ω
in the boundary-nonrotating frame. -/
theorem true_angle_shift(Q:Charge)(L h r v:ℝ)(dφ:Charge)(i:Fin 3):
    (dφ i+omega Q L h i*v)+nonrotGauge Q L h r i*v=
      dφ i+A0 Q (horizonM Q h) L h i r/L*v:=by
  unfold nonrotGauge
  ring
structure Tangent where
  time:ℝ
  radial:ℝ
  dx:Charge
  dμ:Charge
  dφ:Charge
def covAngle(Q:Charge)(L h r:ℝ)(v:Tangent)(i:Fin 3):ℝ:=
  v.dφ i+nonrotGauge Q L h r i*v.time
def gram(Q:Charge)(L h r:ℝ)(μ:Charge)(v w:Tangent):ℝ:=
    sqrt (delta Q r μ)*(-fEF Q (horizonM Q h) L r*v.time*w.time+
      cEF Q r*(v.time*w.radial+v.radial*w.time)+xEF Q L r*(∑i:Fin 3,v.dx i*w.dx i))+
    L^2/sqrt (delta Q r μ)*(∑i:Fin 3,(v.dμ i*w.dμ i+μ i^2*covAngle Q L h r v i*covAngle Q L h r w i)/scalarX Q r i)
def χ(Q:Charge)(L h:ℝ):Tangent:=⟨1,0,0,0,omega Q L h⟩
theorem actual_horizon_dual {Q:Charge}{L h:ℝ}(hp:0<h)(μ:Charge)(v:Tangent):
    gram Q L h h μ (χ Q L h) v=sqrt (delta Q h μ)*cEF Q h*v.radial:=by
  have F:fEF Q (horizonM Q h) L h=0:=by unfold fEF;rw [horizon_zero hp,zero_div]
  simp [gram,χ,covAngle,horizon_connection,F]
  ring
theorem horizon_null {Q:Charge}{L h:ℝ}(hp:0<h)(μ:Charge):
    gram Q L h h μ (χ Q L h) (χ Q L h)=0:=by
  rw [actual_horizon_dual hp]
  simp [χ]
theorem actual_horizon_generator_bounds {Q:Charge}{L h:ℝ}(lp:0<L)(hp:0<h)(qp:∀i,0≤Q i){μ:Charge}
    (unit:∑i:Fin 3,μ i^2=1):
    0<gram Q L h h μ (χ Q L h) ⟨0,1,0,0,0⟩ ∧
    ∀ v:Tangent,v.radial=0→gram Q L h h μ (χ Q L h) v=0:=by
  have C:0<cEF Q h:=by unfold cEF;positivity [root_pos Q h]
  constructor
  · rw [actual_horizon_dual hp]
    positivity [sqrt_pos.mpr (delta_pos hp qp unit)]
  · intro v H
    rw [actual_horizon_dual hp,H,mul_zero]
#print axioms scalar_product
#print axioms actual_boundary_nonrotating
#print axioms actual_horizon_generator_bounds
end AdS5CFT4.Gauge.STUUplift
