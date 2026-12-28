import AdS5CFT4.SUSY.N4TwoLoopMeasuredCasimir
/-! Exact finite-colour Gram and sandwich of the same genuine
adjoint generator-index matrices entering the original Yukawa
tensor. Transfer the earlier actual matrix-commutator sandwich
via the trace-normalized rectangular basis quotient. -/
noncomputable section
namespace AdS5CFT4.SUSY.TwoLoop
open Matrix BigOperators
open AdS5CFT4.Perturbative.AdjointBox AdS5CFT4.Perturbative.QuarticAdjoint
open AdS5CFT4.Perturbative.SudakovColor
open scoped Matrix
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]
theorem color_gram(h:0<N)(B:TraceBasis N ι)(a b:ι):
 (colorYukawa B a*colorYukawa B b).trace=if a=b then (N:ℂ) else 0:=by
 have E(a:ι):insertion (B.T a)=embedMat B (colorYukawa B a):=actual_adjoint_factor h B (B.T a)
 calc
  _=(insertion (B.T a)*insertion (B.T b)).trace:=by rw [E a,E b,embedMat_mul,embedMat_trace]
  _=_:=by rw [insertion_trace_pair,B.traceless,B.traceless,B.orthogonal];split <;>ring
lemma embed_injective(B:TraceBasis N ι):Function.Injective (embedMat B):=by
 intro A C E
 have H:=congrArg (fun X:K N=>basisDual B*X*basisEmbed B) E
 have J(X:Matrix ι ι ℂ):basisDual B*embedMat B X*basisEmbed B=X:=by
  unfold embedMat
  calc
   _=(basisDual B*basisEmbed B)*X*(basisDual B*basisEmbed B):=by
    simp only [Matrix.mul_assoc]
   _=_:=by rw [actual_dual_embed,Matrix.one_mul,Matrix.mul_one]
 rw [J,J] at H
 exact H
theorem actual_color_sandwich(h:0<N)(B:TraceBasis N ι)(a:ι):
 (∑b:ι,colorYukawa B b*colorYukawa B a*colorYukawa B b)=
 ((N:ℂ)/2) • colorYukawa B a:=by
 apply embed_injective B
 have E(b:ι):embedMat B (colorYukawa B b)=insertion (B.T b):=(actual_adjoint_factor h B (B.T b)).symm
 have J:(embedMat B (∑b:ι,colorYukawa B b*colorYukawa B a*colorYukawa B b))=
   ∑b:ι,embedMat B (colorYukawa B b*colorYukawa B a*colorYukawa B b):=by
  unfold embedMat
  rw [Matrix.mul_sum,Matrix.sum_mul]
 rw [J]
 simp only [←embedMat_mul,E]
 have H:embedMat B (((N:ℂ)/2) • colorYukawa B a)=((N:ℂ)/2) • embedMat B (colorYukawa B a):=by
  unfold embedMat;simp only [Matrix.mul_smul,Matrix.smul_mul]
 rw [H,E]
 exact actual_adjoint_sandwich h B (B.T a)
#print axioms color_gram
#print axioms actual_color_sandwich
end AdS5CFT4.SUSY.TwoLoop
