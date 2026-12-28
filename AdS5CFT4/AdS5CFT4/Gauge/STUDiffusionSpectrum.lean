import AdS5CFT4.Gauge.STUDiffusionForceMatrix
noncomputable section
namespace AdS5CFT4.Gauge.STUIncoherent
open Matrix Real AdS5CFT4.Moduli.STU AdS5CFT4.Gauge.HydroSpectrum
open scoped BigOperators

theorem actual_diffusion_real_basis{Q:Charge}{G h:ℝ}(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i)(tp:0<Temp Q 1 h):
    ∃P:Mat,IsUnit P∧∃lam:Fin 3→ℝ,∀j:Fin 3,
      diffusion Q G h (P *ᵥ Pi.single j 1)=lam j • (P *ᵥ Pi.single j 1):=by
  let C:=hydroFactor Q G h
  let H:=hydroForce Q G h
  obtain ⟨P,PU,lam,E⟩:=drift_real_basis C H (actual_hydro_factor_unit gp hp qp tp) (actual_hydro_force_hermitian hp qp tp)
  refine ⟨P,PU,fun i=>Temp Q 1 h*lam i,?_⟩
  intro j
  let v:STUIncoherent.Vec:=P *ᵥ Pi.single j 1
  have F:driftMatrix C H *ᵥ v=lam j • v:=by
    unfold v
    rw [mulVec_mulVec,E,←mulVec_mulVec,diagonal_mulVec_single]
    have J:Pi.single j (lam j*1)=lam j • (Pi.single j (1:ℝ)):=by funext i;by_cases hi:i=j <;>simp [Pi.single_apply,hi,Pi.smul_apply,smul_eq_mul]
    rw [J,mulVec_smul]
  change diffusion Q G h v=(Temp Q 1 h*lam j) • v
  rw [actual_hydro_drift_read gp hp qp,show driftMatrix (hydroFactor Q G h) (hydroForce Q G h) *ᵥ v=lam j • v from F,smul_smul]

theorem actual_negative_diffusion_eigen{Q:Charge}{G h:ℝ}(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i)(tp:0<Temp Q 1 h)
    (Neg:∃a:STUIncoherent.Vec,STUDC.dot a (susceptibility Q G h a)<0):
    ∃lam:ℝ,lam<0∧∃u:STUIncoherent.Vec,u≠0∧diffusion Q G h u=lam • u:=by
  let C:=hydroFactor Q G h
  let H:=hydroForce Q G h
  have N:∃a:STUIncoherent.Vec,a ⬝ᵥ (H *ᵥ a)<0:=by
    obtain ⟨a,an⟩:=Neg
    refine ⟨a,?_⟩
    rw [show H *ᵥ a=susceptibility Q G h a from actual_hydro_force Q G h a]
    exact an
  obtain ⟨lam,ln,u,un,E⟩:=negative_direction_drift_eigen C H (actual_hydro_factor_unit gp hp qp tp) (actual_hydro_force_hermitian hp qp tp) N
  refine ⟨Temp Q 1 h*lam,mul_neg_of_pos_of_neg tp ln,u,un,?_⟩
  rw [actual_hydro_drift_read gp hp qp,show driftMatrix (hydroFactor Q G h) (hydroForce Q G h) *ᵥ u=lam • u from E,smul_smul]
#print axioms actual_diffusion_real_basis
#print axioms actual_negative_diffusion_eigen
end AdS5CFT4.Gauge.STUIncoherent
