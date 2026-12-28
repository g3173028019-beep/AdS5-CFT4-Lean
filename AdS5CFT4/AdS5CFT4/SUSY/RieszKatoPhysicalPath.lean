import AdS5CFT4.SUSY.RieszKatoUnitary
/-! Actual local non-Abelian adiabatic transport on a finite-coupling
isolated CFT spectral cluster. The physical measured marginal derivative
must be continuous along the path, but no simple eigenvalues, continuous
eigenvectors or internal eigenvalue separation is required. -/
noncomputable section
namespace AdS5CFT4.SUSY.Riesz
open Matrix BigOperators Complex Metric Set Filter
open scoped Topology Matrix.Norms.Operator
variable {J:Type*} [Fintype J] [DecidableEq J]

lemma kato_horizontal_block(P D:Mat J)(I:P*P=P):P*kato P D*P=0:=by
  unfold kato
  calc
    _=P*D*(P*P)-(P*P)*D*P:=by noncomm_ring
    _=0:=by rw [I,sub_self]

lemma actual_horizontal_frame(U P₀ P K:Mat J)(UL:star U*U=1)(UR:U*star U=1)
    (T:U*P₀*star U=P)(H:P*K*P=0):
    P₀*(star U*(K*U))*P₀=0:=by
  have A:P₀*star U=star U*P:=by
    rw [←T]
    calc
      _=(star U*U)*P₀*star U:=by rw [UL,one_mul]
      _=_:=by noncomm_ring
  have B:U*P₀=P*U:=by
    rw [←T]
    calc
      _=U*P₀*(star U*U):=by rw [UL,mul_one]
      _=_:=by noncomm_ring
  calc
    _=(P₀*star U)*K*(U*P₀):=by noncomm_ring
    _=(star U*P)*K*(P*U):=by rw [A,B]
    _=star U*(P*K*P)*U:=by noncomm_ring
    _=0:=by rw [H,mul_zero,zero_mul]

theorem actual_local_cluster_transport(H D:ℝ→Mat J)(hH:∀s,(H s).IsHermitian)
    (dH:∀s,HasDerivAt H (D s) s)(CD:Continuous D)(t:ℝ)
    (c:ℂ)(r:ℝ)(hr:0<r)(G:contourFree (H t) c r):
    ∃δ>0,∃U:ℝ→Mat J,U t=1 ∧
      ∀s∈Ioo (t-δ) (t+δ),
      contourFree (H s) c r ∧ HasDerivAt U (physicalKato H D c r s*U s) s ∧
      star (U s)*U s=1 ∧ U s*star (U s)=1 ∧
      U s*projector (H t) c r*star (U s)=projector (H s) c r ∧
      projector (H t) c r*(star (U s)*(physicalKato H D c r s*U s))*projector (H t) c r=0:=by
  let K:=physicalKato H D c r
  let P:=fun s=>projector (H s) c r
  let Q:=fun s=>response (H s) (D s) (H s) c r
  have V:∀ᶠ s in 𝓝 t,contourFree (H s) c r:=
    (dH t).continuousAt.tendsto.eventually ((free_open c r).mem_nhds G)
  obtain ⟨η,hη,GH⟩:=Metric.mem_nhds_iff.mp V
  have CK:∀s∈ball t η,ContinuousAt K s:=fun s hs=>
    actual_physicalKato_continuousAt H D s (dH s).continuousAt CD.continuousAt c r hr.le (GH hs)
  obtain ⟨δ,hδ,dη,U,U₀,U'⟩:=actual_local_matrix_ODE K t η hη CK
  have Gs(s:ℝ)(hs:s∈Ioo (t-δ) (t+δ)):contourFree (H s) c r:=by
    apply GH
    rw [mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have dP(s:ℝ)(hs:s∈Ioo (t-δ) (t+δ)):HasDerivAt P (Q s) s:=
    actual_projector_derivative H s (D s) (dH s) c r hr.le (Gs s hs)
  have Kato(s:ℝ)(hs:s∈Ioo (t-δ) (t+δ)):
      star (K s)= -K s ∧ K s*P s-P s*K s=Q s ∧ P s*Q s*P s=0:=
    actual_Kato_generator H hH s (D s) (dH s) c r hr (Gs s hs)
  have I:=actual_unitary_transport K U P Q t δ hδ U₀ U' dP
    (fun s hs=>(Kato s hs).1) (fun s hs=>(Kato s hs).2.1)
  refine ⟨δ,hδ,U,U₀,fun s hs=>⟨Gs s hs,U' s hs,(I s hs).1,(I s hs).2.1,(I s hs).2.2,?_⟩⟩
  exact actual_horizontal_frame (U s) (P t) (P s) (K s) (I s hs).1 (I s hs).2.1
    (I s hs).2.2 (kato_horizontal_block (P s) (Q s)
      (actual_idempotent (hH s) c r hr ((physical_contour_free_iff (hH s) c r).mp (Gs s hs))))

#print axioms actual_horizontal_frame
#print axioms actual_local_cluster_transport
end AdS5CFT4.SUSY.Riesz
