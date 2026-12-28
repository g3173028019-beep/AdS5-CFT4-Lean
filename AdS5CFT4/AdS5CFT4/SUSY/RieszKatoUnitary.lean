import AdS5CFT4.SUSY.RieszKatoODE
import Mathlib.Analysis.Calculus.MeanValue
/-! The actual local ODE solution is unitary and transports the entire
physical spectral subspace. Both conserved quantities are proved from
their literal zero derivatives, not assuming a connection or frame. -/
noncomputable section
namespace AdS5CFT4.SUSY.Riesz
open Matrix BigOperators Complex Metric Set Filter
open scoped Topology Matrix.Norms.Operator
variable {J:Type*} [Fintype J] [DecidableEq J]

lemma adjoint_derivative(U:ℝ→Mat J)(D:Mat J)(t:ℝ)(h:HasDerivAt U D t):
    HasDerivAt (fun s=>star (U s)) (star D) t:=
  (starMatrixCLM (J:=J)).hasFDerivAt.comp_hasDerivAt t h

lemma actual_unitary_derivative(K U:ℝ→Mat J)(t:ℝ)
    (D:HasDerivAt U (K t*U t) t)(S:star (K t)= -K t):
    HasDerivAt (fun s=>star (U s)*U s) 0 t:=by
  have E:HasDerivAt (fun s=>star (U s)*U s)
      (star (K t*U t)*U t+star (U t)*(K t*U t)) t:=
    (adjoint_derivative U _ t D).mul D
  rw [star_mul,S] at E
  convert E using 1
  noncomm_ring

lemma actual_intertwiner_derivative(K U P Q:ℝ→Mat J)(t:ℝ)
    (D:HasDerivAt U (K t*U t) t)(dP:HasDerivAt P (Q t) t)
    (S:star (K t)= -K t)(F:K t*P t-P t*K t=Q t):
    HasDerivAt (fun s=>star (U s)*P s*U s) 0 t:=by
  have E:HasDerivAt (fun s=>star (U s)*P s*U s)
      ((star (K t*U t)*P t+star (U t)*Q t)*U t+
       (star (U t)*P t)*(K t*U t)) t:=
    ((adjoint_derivative U _ t D).mul dP).mul D
  have T:((star (K t*U t)*P t+star (U t)*Q t)*U t+
      (star (U t)*P t)*(K t*U t))=0:=by
    rw [star_mul,S,←F]
    noncomm_ring
  rw [T] at E
  exact E

theorem actual_unitary_transport(K U P Q:ℝ→Mat J)(t δ:ℝ)(hδ:0<δ)
    (U₀:U t=1)
    (D:∀s∈Ioo (t-δ) (t+δ),HasDerivAt U (K s*U s) s)
    (dP:∀s∈Ioo (t-δ) (t+δ),HasDerivAt P (Q s) s)
    (S:∀s∈Ioo (t-δ) (t+δ),star (K s)= -K s)
    (F:∀s∈Ioo (t-δ) (t+δ),K s*P s-P s*K s=Q s):
    ∀s∈Ioo (t-δ) (t+δ),star (U s)*U s=1 ∧ U s*star (U s)=1 ∧
      U s*P t*star (U s)=P s:=by
  have ht:t∈Ioo (t-δ) (t+δ):=⟨by linarith,by linarith⟩
  intro s hs
  have E:star (U s)*U s=1:=by
    have R:=fun x hx=>actual_unitary_derivative K U x (D x hx) (S x hx)
    have C:=isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (f:=fun x=>star (U x)*U x) (fun x hx=>(R x hx).differentiableAt.differentiableWithinAt)
      (fun x hx=>(R x hx).deriv) hs ht
    simpa [U₀] using C
  have E':U s*star (U s)=1:=mul_eq_one_comm.mp E
  have T:star (U s)*P s*U s=P t:=by
    have R:=fun x hx=>actual_intertwiner_derivative K U P Q x (D x hx) (dP x hx) (S x hx) (F x hx)
    have C:=isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (f:=fun x=>star (U x)*P x*U x) (fun x hx=>(R x hx).differentiableAt.differentiableWithinAt)
      (fun x hx=>(R x hx).deriv) hs ht
    simpa [U₀] using C
  refine ⟨E,E',?_⟩
  calc
    _=U s*(star (U s)*P s*U s)*star (U s):=by rw [T]
    _=(U s*star (U s))*P s*(U s*star (U s)):=by noncomm_ring
    _=P s:=by rw [E',one_mul,mul_one]

#print axioms actual_unitary_derivative
#print axioms actual_intertwiner_derivative
#print axioms actual_unitary_transport
end AdS5CFT4.SUSY.Riesz
