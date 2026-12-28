import AdS5CFT4.SUSY.SU2TraceSpectrumGramSource

/-! Bind the actual traceless Gaussian projection to the
rank-two matrix value readout used by the complete spectrum.
Projection is true polynomial substitution of each matrix
entry's trace-centered value. Thus identities of physical
traceless evaluations imply equal measured Fock states. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2TraceSpectrum
open AdS5CFT4.Perturbative AdS5CFT4.Perturbative.SU2Trace
open Finset MvPolynomial Matrix
open scoped BigOperators

def centerMat(X:M):M:=X-(X.trace/2) • (1:M)

lemma centerMat_trace(X:M):(centerMat X).trace=0:=by
  simp [centerMat,Matrix.trace_sub,Matrix.trace_smul]
lemma centerMat_fixed(X:M)(H:X.trace=0):centerMat X=X:=by simp [centerMat,H]

lemma read_proj_X(X Z:M)(a:Bool)(i j:Fin 2):
    readAt X Z (HolomorphicTraceless.P (MvPolynomial.X (a,i,j)))=
      readAt (centerMat X) (centerMat Z) (MvPolynomial.X (a,i,j)):=by
  rw [HolomorphicTraceless.proj_X]
  cases a <;> by_cases H:i=j <;>
    simp [readAt,centerMat,HolomorphicTraceless.tr,HolomorphicTraceless.c,
      Matrix.trace,Matrix.diag,Matrix.one_apply,H,Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv] <;>ring

theorem actual_projection_read(p:P2)(X Z:M):
    readAt X Z (HolomorphicTraceless.P p)=readAt (centerMat X) (centerMat Z) p:=by
  induction p using MvPolynomial.induction_on with
  | C a=>simp [readAt,HolomorphicTraceless.P,HolomorphicUnitary.T]
  | add p q hp hq=>simp only [map_add,hp,hq]
  | mul_X p i hp=>
    rcases i with ⟨a,i,j⟩
    rw [map_mul,map_mul,map_mul,hp,read_proj_X]

lemma projected_ext(p q:P2)
    (H:∀ X Z:M,X.trace=0→Z.trace=0→ readAt X Z p=readAt X Z q):
    HolomorphicTraceless.P p=HolomorphicTraceless.P q:=by
  apply MvPolynomial.funext
  intro a
  let X:M:=fun i j=>a (false,i,j)
  let Z:M:=fun i j=>a (true,i,j)
  have E:(fun i:AdS5CFT4.Perturbative.Coord (Fin 2)=>if i.1 then Z i.2.1 i.2.2 else X i.2.1 i.2.2)=a:=by
    funext i;rcases i with ⟨b,i,j⟩;cases b <;>rfl
  have J:readAt X Z (HolomorphicTraceless.P p)=readAt X Z (HolomorphicTraceless.P q):=by
    rw [actual_projection_read,actual_projection_read]
    exact H _ _ (centerMat_trace X) (centerMat_trace Z)
  simpa [readAt,E] using J

def measuredState(p:P3):P2:=HolomorphicTraceless.P (traceEmbedding p)

lemma measuredState_nonzero(p:P3)(P:p≠0):measuredState p≠0:=by
  intro H
  apply P
  apply no_trace_relation
  intro X Z hX hZ
  rw [←actual_embedding,←centerMat_fixed X hX,←centerMat_fixed Z hZ,←actual_projection_read]
  change readAt X Z (measuredState p)=0
  rw [H,map_zero]

theorem measured_operator_read(p:P3):oneLoop (measuredState p)=measuredState (physicalOp p):=by
  unfold measuredState
  rw [actual_bool_projection]
  apply projected_ext
  intro X Z hX hZ
  rw [rank_two_actual_D2 _ X Z hX hZ,actual_embedding]

#print axioms actual_projection_read
#print axioms measuredState_nonzero
#print axioms measured_operator_read
end AdS5CFT4.SUSY.SU2TraceSpectrum
