import AdS5CFT4.SUSY.RieszPathDerivative
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Mul
/-! The actual physical contour projector defines the non-Abelian
horizontal generator K=[Π',Π]. Its anti-Hermiticity and exact
commutator evolution follow by differentiating the actual idempotent
and self-adjoint contour identities. -/
noncomputable section
namespace AdS5CFT4.SUSY.Riesz
open Matrix BigOperators Complex Metric Set Filter MeasureTheory
open scoped Topology Matrix.Norms.Operator
variable {J:Type*} [Fintype J] [DecidableEq J]

def kato(P D:Mat J):Mat J:=D*P-P*D

lemma projector_tangent(P D:Mat J)(hP:P*P=P)(T:D*P+P*D=D):P*D*P=0:=by
  have E:=congrArg (fun A:Mat J=>P*A*P) T
  have F:P*D*P+P*D*P=P*D*P:=by
    calc
      _=P*(D*(P*P))+(P*P)*D*P:=by rw [hP];noncomm_ring
      _=P*(D*P+P*D)*P:=by rw [mul_add,add_mul];noncomm_ring
      _=_:=E
  exact add_left_cancel (show P*D*P+P*D*P=P*D*P+0 by simpa using F)

lemma kato_horizontal(P D:Mat J)(hP:P*P=P)(T:D*P+P*D=D):
    kato P D*P-P*kato P D=D:=by
  have E:=projector_tangent P D hP T
  calc
    _=D*(P*P)+(P*P)*D-(P*D*P+P*D*P):=by unfold kato;noncomm_ring
    _=D:=by rw [hP,E,add_zero,sub_zero,T]

lemma kato_antiHermitian(P D:Mat J)(hP:star P=P)(hD:star D=D):
    star (kato P D)= -kato P D:=by
  unfold kato
  rw [star_sub,star_mul,star_mul,hP,hD]
  abel

def starMatrixCLM:Mat J→L[ℝ]Mat J where
  toLinearMap:={
    toFun:=star
    map_add':=star_add
    map_smul':=fun r A=>by rw [star_smul,star_trivial];rfl}
  cont:=continuous_id.matrix_conjTranspose

theorem actual_projector_tangents(P:ℝ→Mat J)(t:ℝ)(D:Mat J)(dP:HasDerivAt P D t)
    (I:∀ᶠ s in 𝓝 t,P s*P s=P s)(S:∀ᶠ s in 𝓝 t,star (P s)=P s):
    D*P t+P t*D=D ∧ star D=D:=by
  have E:HasDerivAt P (D*P t+P t*D) t:=
    (dP.mul dP).congr_of_eventuallyEq (I.mono fun s h=>h.symm)
  have W₁:HasDerivAt (fun x=>star (P x)) (star D) t:=
    (starMatrixCLM (J:=J)).hasFDerivAt.comp_hasDerivAt t dP
  have W:HasDerivAt P (star D) t:=
    W₁.congr_of_eventuallyEq (S.mono fun s h=>h.symm)
  exact ⟨E.unique dP,W.unique dP⟩

theorem actual_Kato_generator(H:ℝ→Mat J)(hH:∀t,(H t).IsHermitian)
    (t:ℝ)(D:Mat J)(dH:HasDerivAt H D t)
    (c:ℂ)(r:ℝ)(hr:0<r)(G:contourFree (H t) c r):
    let P:=projector (H t) c r
    let Q:=response (H t) D (H t) c r
    star (kato P Q)= -kato P Q ∧ kato P Q*P-P*kato P Q=Q ∧ P*Q*P=0:=by
  have V:=dH.continuousAt.tendsto.eventually ((free_open c r).mem_nhds G)
  have I:∀ᶠ s in 𝓝 t,projector (H s) c r*projector (H s) c r=projector (H s) c r:=
    V.mono fun s v=>actual_idempotent (hH s) c r hr ((physical_contour_free_iff (hH s) c r).mp v)
  have S:∀ᶠ s in 𝓝 t,star (projector (H s) c r)=projector (H s) c r:=
    V.mono fun s v=>actual_selfadjoint (hH s) c r hr ((physical_contour_free_iff (hH s) c r).mp v)
  have R:=actual_projector_derivative H t D dH c r hr.le G
  obtain ⟨T,W⟩:=actual_projector_tangents _ _ _ R I S
  exact ⟨kato_antiHermitian _ _ (S.self_of_nhds) W,
    kato_horizontal _ _ I.self_of_nhds T,projector_tangent _ _ I.self_of_nhds T⟩

#print axioms actual_projector_tangents
#print axioms actual_Kato_generator
end AdS5CFT4.SUSY.Riesz
