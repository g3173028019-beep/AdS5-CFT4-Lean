import AdS5CFT4.Gauge.STUDiffusionGram
import AdS5CFT4.Gauge.STUIncoherentDiffusion
noncomputable section
namespace AdS5CFT4.Gauge.STUIncoherent
open Matrix Real AdS5CFT4.Moduli.STU AdS5CFT4.Gauge.HydroSpectrum
open scoped BigOperators

def hydroForceLin(Q:Charge)(G h:ℝ):STUIncoherent.Vec→ₗ[ℝ]STUIncoherent.Vec where
  toFun:=susceptibility Q G h
  map_add':=by
    intro a b
    change susceptibility Q G h (fun i=>a i+b i)=fun i=>susceptibility Q G h a i+susceptibility Q G h b i
    unfold susceptibility STUDC.chargeSusceptibility
    rw [STUDC.betaResponse_add]
    funext i;ring
  map_smul':=by
    intro r a
    change susceptibility Q G h (fun i=>r*a i)=fun i=>r*susceptibility Q G h a i
    unfold susceptibility STUDC.chargeSusceptibility
    rw [STUDC.betaResponse_scale]
    funext i;ring

def hydroForce(Q:Charge)(G h:ℝ):Mat:=fun i j=>susceptibility Q G h (Pi.single j 1) i

theorem actual_hydro_force(Q:Charge)(G h:ℝ)(a:STUIncoherent.Vec):
    hydroForce Q G h *ᵥ a=susceptibility Q G h a:=by
  have A:a=∑j:Fin 3,a j • Pi.single j 1:=by
    funext i;rw [Finset.sum_apply]
    simp [Pi.single_apply,eq_comm,Pi.smul_apply,smul_eq_mul]
  calc
    _=∑j:Fin 3,a j • susceptibility Q G h (Pi.single j 1):=by
      funext i;rw [Finset.sum_apply]
      simp [hydroForce,Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,mul_comm]
    _=hydroForceLin Q G h (∑j:Fin 3,a j • Pi.single j 1):=by simp only [map_sum,map_smul];rfl
    _=_:=by rw [←A];rfl

theorem actual_hydro_force_hermitian{Q:Charge}{G h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(tp:0<Temp Q 1 h):
    (hydroForce Q G h).IsHermitian:=by
  apply Matrix.IsHermitian.ext
  intro i j
  have S:=STUDC.susceptibility_symmetric (STUDC.tempFactor_pos (by norm_num:0<(1:ℝ)) hp qp tp) (common 1 G) (entropy0 Q h)
    (Pi.single i (1:ℝ)) (Pi.single j (1:ℝ))
  have D(k:Fin 3)(v:STUIncoherent.Vec):STUDC.dot (Pi.single k 1) v=v k:=by unfold STUDC.dot;simp [Pi.single_apply,eq_comm]
  rw [D,D] at S
  simpa [hydroForce,susceptibility] using S.symm

theorem actual_hydro_drift_read{Q:Charge}{G h:ℝ}(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i)(a:STUIncoherent.Vec):
    diffusion Q G h a=Temp Q 1 h • (driftMatrix (hydroFactor Q G h) (hydroForce Q G h) *ᵥ a):=by
  unfold driftMatrix
  rw [actual_hydro_factor_gram gp hp qp,←mulVec_mulVec,actual_hydro_force]
  rfl
#print axioms actual_hydro_force
#print axioms actual_hydro_force_hermitian
#print axioms actual_hydro_drift_read
end AdS5CFT4.Gauge.STUIncoherent
