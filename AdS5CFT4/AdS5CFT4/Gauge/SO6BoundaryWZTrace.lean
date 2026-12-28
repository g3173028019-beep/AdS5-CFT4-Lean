import AdS5CFT4.Gauge.SO6BoundaryGaugeVariation
/-! Actual four-coordinate trace cancellations in the local
non-Abelian Wess--Zumino test. The orientation signs are from
literal wedge shuffles and cyclic ordinary matrix trace,
not an assumed graded identity. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO6CS.Boundary4
open AdS5CFT4.Gauge.SO6CS Matrix

theorem assoc_111(A B C:One)(i j k:Ix):
    w21 (w11 A B) C i j k=w12 A (w11 B C) i j k:=by
  unfold w21 w11 w12
  noncomm_ring

def word4(A B C D:One):Four:=w13 A (w12 B (w11 C D))
def traceWord4(A B C D:One)(i j k l:Ix):ℂ:=(word4 A B C D i j k l).trace

theorem trace_word4_rotate(A B C D:One)(i j k l:Ix):
    traceWord4 A B C D i j k l= -traceWord4 D A B C i j k l:=by
  have E:w12 B (w11 C D)=w21 (w11 B C) D:=by
    funext a b c
    exact (assoc_111 B C D a b c).symm
  unfold traceWord4 word4
  rw [E,assoc_121,trace_switch]

theorem trace_word4_double(A B C D:One)(i j k l:Ix):
    traceWord4 A B C D i j k l= traceWord4 C D A B i j k l:=by
  rw [trace_word4_rotate A B C D,trace_word4_rotate D A B C,neg_neg]

theorem trace_inhom_difference(A:One)(P:Two)(L S:One)(i j k l:Ix):
    (w13 L (gaugeInhom A P S) i j k l).trace-(w13 S (gaugeInhom A P L) i j k l).trace=
      (w22 (w11 L S) (da P) i j k l-w22 (w11 S L) (da P) i j k l).trace:=by
  unfold gaugeInhom
  simp only [w13_add,w13_scale,w13_sub,Matrix.trace_add,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul]
  rw [assoc_112 L S _,assoc_112 S L _]
  change (w22 (w11 L S) (da P) i j k l).trace+
      (1/2:ℂ)*(traceWord4 L S A A i j k l-traceWord4 L A S A i j k l-traceWord4 L A A S i j k l)-
    ((w22 (w11 S L) (da P) i j k l).trace+
      (1/2:ℂ)*(traceWord4 S L A A i j k l-traceWord4 S A L A i j k l-traceWord4 S A A L i j k l))=_
  rw [trace_word4_rotate L A A S,trace_word4_rotate S A A L,trace_word4_double L A S A]
  ring

def traceHomPair(L S Λ Sigma C:Mat):ℂ:=
    (-(S*comm C Λ)+L*comm C Sigma+(comm L Sigma+comm Λ S)*C).trace
theorem traceHomPair_zero(L S Λ Sigma C:Mat):traceHomPair L S Λ Sigma C=0:=by
  unfold traceHomPair comm
  simp only [Matrix.mul_sub,Matrix.add_mul,Matrix.sub_mul,Matrix.trace_add,Matrix.trace_sub,Matrix.trace_neg]
  rw [←Matrix.mul_assoc S C Λ,←Matrix.mul_assoc L C Sigma,
    Matrix.trace_mul_comm (S*C) Λ,Matrix.trace_mul_comm (L*C) Sigma]
  simp only [Matrix.mul_assoc]
  ring

theorem trace_homogeneous_cancels(C:Three)(Λ Sigma:Mat)(L S:One)(i j k l:Ix):
    -(w13 S (fun a b c=>comm (C a b c) Λ) i j k l).trace+
      (w13 L (fun a b c=>comm (C a b c) Sigma) i j k l).trace+
      (w13 (paramCommDerivative Λ Sigma L S) C i j k l).trace=0:=by
  have E:-(w13 S (fun a b c=>comm (C a b c) Λ) i j k l).trace+
      (w13 L (fun a b c=>comm (C a b c) Sigma) i j k l).trace+
      (w13 (paramCommDerivative Λ Sigma L S) C i j k l).trace=
      traceHomPair (L i) (S i) Λ Sigma (C j k l)-traceHomPair (L j) (S j) Λ Sigma (C i k l)+
      traceHomPair (L k) (S k) Λ Sigma (C i j l)-traceHomPair (L l) (S l) Λ Sigma (C i j k):=by
    unfold w13 paramCommDerivative traceHomPair
    simp only [Matrix.trace_add,Matrix.trace_sub,Matrix.trace_neg,Matrix.add_mul]
    ring
  rw [E]
  simp [traceHomPair_zero]
#print axioms trace_word4_rotate
#print axioms trace_inhom_difference
#print axioms trace_homogeneous_cancels
end AdS5CFT4.Gauge.SO6CS.Boundary4
