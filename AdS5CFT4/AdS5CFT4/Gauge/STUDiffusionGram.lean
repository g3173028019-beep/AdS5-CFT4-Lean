import AdS5CFT4.Gauge.HydroCongruenceSpectrum
import AdS5CFT4.Gauge.STUIncoherentMatrix
noncomputable section
namespace AdS5CFT4.Gauge.STUIncoherent
open Matrix Real AdS5CFT4.Moduli.STU AdS5CFT4.Gauge.HydroSpectrum
open scoped BigOperators

def hydroFactor(Q:Charge)(G h:ℝ):Mat:=fun i j=>sqrt (sigmaH Q G h i)*transfer Q h i j

def hydroRegular(Q:Charge)(G h:ℝ):Mat:=fun i j=>regular Q G h i j

theorem hydro_factor_apply(Q:Charge)(G h:ℝ)(a:STUIncoherent.Vec)(i:Fin 3):
    (hydroFactor Q G h *ᵥ a) i=sqrt (sigmaH Q G h i)*modeA Q a h i:=by
  unfold hydroFactor Matrix.mulVec dotProduct
  rw [←map_of_source Q h a i,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j _;ring

theorem actual_hydro_factor_unit{Q:Charge}{G h:ℝ}(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i)(tp:0<Temp Q 1 h):IsUnit (hydroFactor Q G h):=by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro a b H
  apply sub_eq_zero.mp
  have W:hydroFactor Q G h *ᵥ (a-b)=0:=by rw [mulVec_sub,H,sub_self]
  apply actual_map_injective hp qp tp (a-b)
  intro i
  have E:=congrFun W i
  rw [hydro_factor_apply] at E
  exact (mul_eq_zero.mp E).resolve_left (sqrt_pos.mpr (STUDC.horizon_conductance_pos (by norm_num:0<(1:ℝ)) gp hp qp i)).ne'

theorem actual_hydro_factor_gram{Q:Charge}{G h:ℝ}(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i):
    (hydroFactor Q G h)ᵀ*hydroFactor Q G h=hydroRegular Q G h:=by
  ext i j
  change (∑k:Fin 3, (sqrt (sigmaH Q G h k)*transfer Q h k i)*(sqrt (sigmaH Q G h k)*transfer Q h k j))=∑k:Fin 3,sigmaH Q G h k*transfer Q h k i*transfer Q h k j
  apply Finset.sum_congr rfl
  intro k _
  change (sqrt (sigmaH Q G h k)*transfer Q h k i)*(sqrt (sigmaH Q G h k)*transfer Q h k j)=_
  have E:sqrt (sigmaH Q G h k)^2=sigmaH Q G h k:=sq_sqrt (STUDC.horizon_conductance_pos (by norm_num:0<(1:ℝ)) gp hp qp k).le
  linear_combination transfer Q h k i*transfer Q h k j*E
#print axioms actual_hydro_factor_unit
#print axioms actual_hydro_factor_gram
end AdS5CFT4.Gauge.STUIncoherent
