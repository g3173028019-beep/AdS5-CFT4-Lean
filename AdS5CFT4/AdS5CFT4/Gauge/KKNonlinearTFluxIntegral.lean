import AdS5CFT4.Gauge.KKNonlinearTFluxDivergence
import AdS5CFT4.Gauge.KKNonAbelianFrame
import AdS5CFT4.Moduli.D3Flux
/-! Arbitrary positive T total original magnetic F5 angular flux.
The actual tangent divergence is the frame trace of its measured
ambient derivative. Standard compact boundaryless sphere Stokes
(integrability and integral of the divergence zero for this
smooth tangent field) is the explicit global mathematical input.
No 10d Einstein equation or assumed fixed magnetic flux is used.
-/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open AdS5CFT4.Moduli Real MeasureTheory Matrix Set
open scoped BigOperators
local instance : IsFiniteMeasure sphereMeasure:=inferInstanceAs
    (IsFiniteMeasure ((volume:Measure D3Transverse).toSphere))

theorem actual_tangent_divergence_trace(Ts:Mat)(y:Vec)(V:T→Vec)(hf:orthFrame y V):
    sphereDiv Ts y=∑i:T,dot (V i) (action (fluxDerivative Ts y) (V i)):=by
  let O:=fullFrame y V
  let A:=fluxDerivative Ts y
  have E:O*Oᵀ=1:=mul_eq_one_comm.mp hf
  have Tr:(Oᵀ*A*O).trace=A.trace:=by
    rw [Matrix.trace_mul_comm,show O*(Oᵀ*A)=(O*Oᵀ)*A by noncomm_ring,E,one_mul]
  have J(i:I):(Oᵀ*A*O) i i=dot (Fin.cases y V i) (action A (Fin.cases y V i)):=by
    rw [Matrix.mul_assoc]
    change (∑ j:I,Fin.cases y V i j*(∑k:I,A j k*Fin.cases y V i k))=_
    rfl
  unfold Matrix.trace at Tr
  simp only [Matrix.diag_apply,J] at Tr
  rw [Fin.sum_univ_succ] at Tr
  change dot y (action A y)+(∑i:T,dot (V i) (action A (V i)))=Matrix.trace A at Tr
  unfold sphereDiv
  change Matrix.trace A-dot y (action A y)=_
  linarith

def fluxPoint(ω:FiveSphere):Vec:=fun i=>ω.val i
theorem actual_fluxPoint_unit(ω:FiveSphere):unit (fluxPoint ω):=by
  unfold unit dot fluxPoint
  have E:‖ω.val‖^2=∑i:I,(ω.val i)^2:=EuclideanSpace.real_norm_sq_eq _
  rw [show (∑i:I,ω.val i*ω.val i)=(∑i:I,(ω.val i)^2) by simp [pow_two],←E,norm_eq_of_mem_sphere ω]
  norm_num

/-- Standard global divergence theorem for this actual smooth
sphere-tangent field, stated explicitly; not the flux conclusion. -/
def CompactSphereStokes(Ts:Mat):Prop:=
    Integrable (fun ω:FiveSphere=>sphereDiv Ts (fluxPoint ω)) sphereMeasure ∧
      (∫ω:FiveSphere,sphereDiv Ts (fluxPoint ω) ∂sphereMeasure)=0

theorem actual_total_magnetic_flux(Ts:Mat)(hp:positiveScalar Ts)(st:CompactSphereStokes Ts):
    Integrable (fun ω:FiveSphere=>fluxDensity Ts (fluxPoint ω)) sphereMeasure ∧
      (∫ω:FiveSphere,fluxDensity Ts (fluxPoint ω) ∂sphereMeasure)=4*π^3:=by
  have E:(fun ω:FiveSphere=>fluxDensity Ts (fluxPoint ω))=
      fun ω=>4+sphereDiv Ts (fluxPoint ω):=by
    funext ω
    exact actual_magnetic_density_divergence Ts hp _ (actual_fluxPoint_unit ω)
  rw [E]
  have C:Integrable (fun _:FiveSphere=>(4:ℝ)) sphereMeasure:=integrable_const 4
  refine ⟨C.add st.1,?_⟩
  rw [integral_add C st.1,integral_const,smul_eq_mul,fiveSphere_area,st.2]
  ring

def physicalMagneticFlux(L:ℝ)(Ts:Mat):ℝ:=
    ∫ω:FiveSphere,L^4*fluxDensity Ts (fluxPoint ω) ∂sphereMeasure
theorem actual_physical_magnetic_flux(L:ℝ)(Ts:Mat)(hp:positiveScalar Ts)(st:CompactSphereStokes Ts):
    physicalMagneticFlux L Ts=4*π^3*L^4:=by
  unfold physicalMagneticFlux
  rw [integral_const_mul,(actual_total_magnetic_flux Ts hp st).2]
  ring
#print axioms actual_tangent_divergence_trace
#print axioms actual_total_magnetic_flux
#print axioms actual_physical_magnetic_flux
end AdS5CFT4.Gauge.KKNonAbelian
