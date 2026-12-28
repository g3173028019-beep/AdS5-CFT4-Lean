import AdS5CFT4.Moduli.STUHorizon
import AdS5CFT4.Moduli.STUFirstLaw
import AdS5CFT4.Moduli.STUElectric
/-! The independently measured horizon and Gauss readouts coincide
with the actual thermodynamic first law. Canonical five-dimensional
charge is conjugate to A_i; the S⁵ angular normalization uses
A_R,i=A_i/L and the conjugate charge density multiplied by L. -/
noncomputable section
namespace AdS5CFT4.Moduli.STU
open Real Filter Set
open scoped Topology BigOperators
def common(L G:ℝ):ℝ:=1/(16*π*G*L^3)
def canonicalDensity(Q:Charge)(M L G r:ℝ)(i:Fin 3):ℝ:= -radialFlux Q M L r i/(16*π*G)
def boundaryChem(Q:Charge)(L h:ℝ)(i:Fin 3):ℝ:=chem Q L h i/L
def boundaryDensity(Q:Charge)(L G h:ℝ)(i:Fin 3):ℝ:=L*common L G*stateCharge Q L h i
theorem true_Gauss_charge {Q:Charge}{L G h r:ℝ}(lp:0<L)(hp:0<h)(rp:0<r)(qp:∀i,0≤Q i)(i:Fin 3):
    canonicalDensity Q (horizonM Q h) L G r i=common L G*stateCharge Q L h i:=by
  unfold canonicalDensity
  rw [physical_flux lp rp qp]
  unfold common stateCharge j0
  ring
theorem actual_boundary_chem {Q:Charge}{L h:ℝ}(lp:0<L)(hp:0<h)(qp:∀i,0≤Q i)(i:Fin 3):
    Tendsto (fun r=>A0 Q (horizonM Q h) L h i r/L) atTop (𝓝 (boundaryChem Q L h i)):=by
  have b:Tendsto (fun r:ℝ=>B Q r i) atTop atTop:=
    (tendsto_pow_atTop (show 2≠0 by decide)).atTop_add tendsto_const_nhds
  have z:=tendsto_inv_atTop_zero.comp b
  have lim:=((z.const_sub (w Q h i)).const_mul (sqrt (horizonM Q h*Q i)/L)).div_const L
  change Tendsto (fun r=>A0 Q (horizonM Q h) L h i r/L) atTop
    (𝓝 ((sqrt (horizonM Q h*Q i)/L*(w Q h i-0))/L)) at lim
  unfold boundaryChem chem j0
  simpa [w,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using lim
theorem actual_entropy_density {Q:Charge}{L G h:ℝ}(lp:0<L)(hp:0<h)(qp:∀i,0≤Q i):
    sqrt (xEF Q L h^3)/(4*G)=common L G*stateEntropy Q h:=by
  rw [horizon_area lp hp qp]
  unfold common stateEntropy
  by_cases h0:G=0
  · simp [h0]
  · field_simp [lp.ne',h0,pi_ne_zero] <;>ring
theorem scaled_first_law {Q:Charge}{L G h:ℝ}(lp:0<L)(hp:0<h)(qp:∀i,0<Q i)(dQ:Charge)(dh:ℝ):
    deriv (fun t=>common L G*stateEnergy (pathQ Q dQ t) L (pathH h dh t)) 0=
    Temp Q L h*deriv (fun t=>common L G*stateEntropy (pathQ Q dQ t) (pathH h dh t)) 0+
    ∑i:Fin 3,(boundaryChem Q L h i*
      deriv (fun t=>boundaryDensity (pathQ Q dQ t) L G (pathH h dh t) i) 0):=by
  have qn:∀i,0≤Q i:=fun i=>(qp i).le
  rw [((actual_eVar hp qn dQ dh).const_mul (common L G)).deriv,
    ((actual_sVar hp qn dQ dh).const_mul (common L G)).deriv]
  simp_rw [boundaryDensity,((actual_qVar hp lp qp dQ dh _).const_mul (L*common L G)).deriv]
  have e:=first_law lp hp qp dQ dh
  rw [(actual_eVar hp qn dQ dh).deriv,(actual_sVar hp qn dQ dh).deriv] at e
  simp_rw [(actual_qVar hp lp qp dQ dh _).deriv] at e
  have term(i:Fin 3):boundaryChem Q L h i*(L*common L G*qVar Q dQ L h dh i)=
      common L G*(chem Q L h i*qVar Q dQ L h dh i):=by
    unfold boundaryChem
    field_simp [lp.ne'] <;>ring
  simp_rw [term,←Finset.mul_sum]
  linear_combination common L G*e
#print axioms true_Gauss_charge
#print axioms actual_boundary_chem
#print axioms actual_entropy_density
#print axioms scaled_first_law
end AdS5CFT4.Moduli.STU
