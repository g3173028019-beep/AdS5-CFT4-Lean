import AdS5CFT4.SUSY.RieszKatoClusterHamiltonian
import AdS5CFT4.SUSY.RieszClusterOPEFlow
/-! The measured physical normalized marginal source in the actual locally
transported finite cluster determines its non-Abelian finite-g Hamiltonian
flow. The original total OPE weight is exactly the transported source's
quadratic form with the fixed reference cluster projector. -/
noncomputable section
namespace AdS5CFT4.SUSY.Riesz
open Matrix BigOperators Complex Metric Set Filter
open scoped Topology Matrix.Norms.Operator
variable {J:Type*} [Fintype J] [DecidableEq J]

lemma actual_transport_OPE(U P₀ P:Mat J)(T:U*P₀*star U=P)(v:J→ℂ):
    packetRead v P v=packetRead (star U*ᵥv) P₀ (star U*ᵥv):=by
  unfold packetRead
  rw [star_mulVec,←dotProduct_mulVec,star_eq_conjTranspose,conjTranspose_conjTranspose,
    mulVec_mulVec,mulVec_mulVec]
  rw [←T]
  rfl


theorem actual_physical_marginal_cluster_flow(H C:ℝ→Mat J)(hH:∀s,(H s).IsHermitian)
    (dH:∀s,HasDerivAt H ((-(2*Real.pi^2):ℝ) • C s) s)(CC:Continuous C)(t:ℝ)
    (c:ℂ)(r:ℝ)(hr:0<r)(G:contourFree (H t) c r):
    ∃δ>0,∃U:ℝ→Mat J,U t=1 ∧
      ∀s∈Ioo (t-δ) (t+δ),
      star (U s)*U s=1 ∧ U s*star (U s)=1 ∧
      U s*projector (H t) c r*star (U s)=projector (H s) c r ∧
      HasDerivAt (clusterHamiltonian (projector (H t) c r) U H)
        ((-(2*Real.pi^2):ℝ) •
          (projector (H t) c r*(star (U s)*C s*U s)*projector (H t) c r)) s ∧
      ∀v:J→ℂ,weight (H s) c r v=packetRead (star (U s)*ᵥv) (projector (H t) c r) (star (U s)*ᵥv):=by
  let D:=fun s=>(-(2*Real.pi^2):ℝ) • C s
  have DC:Continuous D:=by
    change Continuous (fun s:ℝ=>(-(2*Real.pi^2):ℝ) • C s)
    exact (continuous_const (y:=(-(2*Real.pi^2):ℝ))).smul CC
  obtain ⟨δ,hδ,U,U₀,V⟩:=actual_local_cluster_transport H D hH dH DC t c r hr G
  refine ⟨δ,hδ,U,U₀,?_⟩
  intro s hs
  obtain ⟨F,U',L,R,T,A⟩:=V s hs
  let P:=projector (H s) c r
  let K:=physicalKato H D c r s
  have W:=actual_Kato_generator H hH s (D s) (dH s) c r hr F
  have P2:=actual_idempotent (hH s) c r hr ((physical_contour_free_iff (hH s) c r).mp F)
  have E:=actual_cluster_H_derivative U H (projector (H t) c r) P K (D s) s U' (dH s)
    W.1 L R T (actual_commutes_H (hH s) c r hr F)
    (kato_horizontal_block P (response (H s) (D s) (H s) c r) P2)
  unfold D at E
  simp only [Matrix.mul_smul,Matrix.smul_mul] at E
  exact ⟨L,R,T,E,fun v=>actual_transport_OPE (U s) (projector (H t) c r) P T v⟩

#print axioms actual_transport_OPE
#print axioms actual_physical_marginal_cluster_flow
end AdS5CFT4.SUSY.Riesz
