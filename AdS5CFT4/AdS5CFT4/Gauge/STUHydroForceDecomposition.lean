import AdS5CFT4.Gauge.STUDiffusionGrowingMode
noncomputable section
namespace AdS5CFT4.Gauge.STUIncoherent
open Real AdS5CFT4.Moduli.STU
open scoped BigOperators

def hydroEnthalpy(Q:Charge)(G h:ℝ):ℝ:=4*common 1 G*horizonM Q h

def hydroEnergyJet(Q:Charge)(G h alpha:ℝ)(y:STUIncoherent.Vec):ℝ:=
  common 1 G*horizonM Q h*(4*alpha+2*zsum (STUDC.ratio Q h) y)
def hydroChargeJet(Q:Charge)(G h alpha:ℝ)(y:STUIncoherent.Vec):STUIncoherent.Vec:=
  fun i=>2*common 1 G*entropy0 Q h*drift alpha (STUDC.ratio Q h) y i

def hydroAdiabaticCharge(Q:Charge)(G h:ℝ)(e:ℝ)(n:STUIncoherent.Vec):STUIncoherent.Vec:=
  fun i=>n i-boundaryDensity Q 1 G h i/hydroEnthalpy Q G h*e

theorem hydro_entropy_ratio_binding{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i):
    (fun i=>entropy0 Q h*STUDC.ratio Q h i)=j0 Q h:=by
  funext i;unfold STUDC.ratio
  have sp:0<entropy0 Q h:=sqrt_pos.mpr (Ppos hp qp)
  field_simp [sp.ne']

theorem actual_hydro_energy_affine_jet{Q:Charge}{G h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(alpha:ℝ)(y:STUIncoherent.Vec):
    HasDerivAt (fun t=>3*common 1 G*energy0 (entropy0 Q h*sf alpha t)
      (fun i=>entropy0 Q h*cf (STUDC.ratio Q h i) (drift alpha (STUDC.ratio Q h) y i) t)) (hydroEnergyJet Q G h alpha y) 0:=by
  have sp:=sqrt_pos.mpr (Ppos hp qp)
  apply ((STUDC.actual_energy_constrained_jet sp alpha (STUDC.ratio Q h) y).const_mul (3*common 1 G)).congr_deriv
  change 3*common 1 G*(energy0 (entropy0 Q h) (fun i=>entropy0 Q h*STUDC.ratio Q h i)*((4*alpha+2*zsum (STUDC.ratio Q h) y)/3)) = hydroEnergyJet Q G h alpha y
  rw [hydro_entropy_ratio_binding hp qp,true_energy0 hp qp]
  unfold hydroEnergyJet;ring

theorem actual_hydro_charge_affine_jet(Q:Charge)(G h alpha:ℝ)(y:STUIncoherent.Vec)(i:Fin 3):
    HasDerivAt (fun t=>2*common 1 G*entropy0 Q h*cf (STUDC.ratio Q h i) (drift alpha (STUDC.ratio Q h) y i) t) (hydroChargeJet Q G h alpha y i) 0:=by
  exact (cf_jet (STUDC.ratio Q h i) (drift alpha (STUDC.ratio Q h) y i) 0).const_mul (2*common 1 G*entropy0 Q h)

theorem actual_incoherent_affine_tangent{Q:Charge}{G h:ℝ}(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i)(alpha:ℝ)(y:STUIncoherent.Vec):
    hydroAdiabaticCharge Q G h (hydroEnergyJet Q G h alpha y) (hydroChargeJet Q G h alpha y)=
      STUDC.physicalChargeTangent (common 1 G) (entropy0 Q h) (STUDC.ratio Q h) y:=by
  have K:0<common 1 G:=by unfold common;positivity
  have M:=horizonM_pos hp qp
  have sp:=sqrt_pos.mpr (Ppos hp qp)
  funext i
  have N:boundaryDensity Q 1 G h i=2*common 1 G*entropy0 Q h*STUDC.ratio Q h i:=by
    have Z:=congrFun (hydro_entropy_ratio_binding hp qp) i
    unfold boundaryDensity stateCharge
    rw [mul_assoc (2*common 1 G) (entropy0 Q h) (STUDC.ratio Q h i),Z]
    ring
  unfold hydroAdiabaticCharge hydroChargeJet hydroEnergyJet hydroEnthalpy STUDC.physicalChargeTangent
  rw [N]
  unfold drift
  field_simp [K.ne',M.ne'] <;>ring

theorem actual_full_hydro_force_tangent{Q:Charge}{G h:ℝ}(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i)(tp:0<Temp Q 1 h)(alpha:ℝ)(y:STUIncoherent.Vec):
    susceptibility Q G h (hydroAdiabaticCharge Q G h (hydroEnergyJet Q G h alpha y) (hydroChargeJet Q G h alpha y))=
      STUDC.betaJet (STUDC.ratio Q h) y:=by
  let x:=STUDC.ratio Q h
  let K:=common 1 G
  let s:=entropy0 Q h
  have kp:0<K:=by unfold K common;positivity
  have sp:0<s:=sqrt_pos.mpr (Ppos hp qp)
  have dp:0<STUDC.tempFactor x:=STUDC.tempFactor_pos (by norm_num:0<(1:ℝ)) hp qp tp
  rw [actual_incoherent_affine_tangent gp hp qp]
  change STUDC.chargeSusceptibility K s x (STUDC.physicalChargeTangent K s x y)=STUDC.betaJet x y
  have E:=STUDC.actual_charge_susceptibility kp sp dp (STUDC.isochoricDrift x y)
  rw [STUDC.isochoric_left_inverse dp] at E
  unfold STUDC.betaResponse at E
  rw [STUDC.isochoric_left_inverse dp] at E
  exact E
#print axioms actual_hydro_energy_affine_jet
#print axioms actual_incoherent_affine_tangent
#print axioms actual_full_hydro_force_tangent
end AdS5CFT4.Gauge.STUIncoherent
