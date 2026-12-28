import AdS5CFT4.Perturbative.SudakovThreeChord
import AdS5CFT4.Perturbative.SudakovColorBasisBridge

/-! The literal structure-constant color contractions
A,B,C of Gehrmann–Henn–Huber arXiv:1112.4524v1,
Eq.(2.8). Their fundamental normalization Tr(T'T')=δ
with −i/√2 in Eq.(2.9) equals our actual standard
half-trace normalization after T'=√2 T. The precise
vertex transposes retain the signs of the source, rather
than confusing signed f tensors with adjoint traces. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SudakovColor
open Matrix Finset
open AdS5CFT4.Perturbative.AdjointBox AdS5CFT4.Perturbative.QuarticAdjoint
open AdS5CFT4.Perturbative.ThermalHard
open scoped BigOperators
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]

theorem cyclic_struct (B:TraceBasis N ι)(a b c:ι):
    structConst B a b c=structConst B b c a:=by
  unfold structConst bracket
  simp only [Matrix.mul_sub,Matrix.trace_sub]
  have E:(B.T a*(B.T b*B.T c)).trace=(B.T b*(B.T c*B.T a)).trace:=
    by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (B.T a) (B.T b*B.T c)
  have F:(B.T a*(B.T c*B.T b)).trace=(B.T b*(B.T a*B.T c)).trace:=
    Matrix.trace_mul_cycle' _ _ _
  rw [E,F]

def vertex (B:TraceBasis N ι)(g:ι):Matrix ι ι ℂ:=
  fun a b=>structConst B a b g

theorem vertex_transpose (B:TraceBasis N ι)(g:ι):
    (vertex B g)ᵀ= -vertex B g:=by
  ext a b
  change structConst B b a g= -structConst B a b g
  rw [cyclic_struct B b a g,anti_bc]

theorem indexAdj_generator (B:TraceBasis N ι)(g:ι):
    indexAdj B (B.T g)=(-Complex.I) • vertex B g:=by
  ext a b
  change 2*(B.T a*bracket (B.T g) (B.T b)).trace=(-Complex.I)*structConst B a b g
  have E:Complex.I*structConst B a g b=2*(B.T a*bracket (B.T g) (B.T b)).trace:=by
    unfold structConst
    rw [←mul_assoc,show Complex.I*(-(2*Complex.I))=(2:ℂ) by
      calc _= -2*Complex.I^2:=by ring
           _=2:=by rw [Complex.I_sq];ring]
  rw [←E,anti_bc B a b g]
  ring

theorem six_vertex_trace (h:0 < N)(B:TraceBasis N ι)(a b c d e f:ι):
    (D B a*D B b*D B c*D B d*D B e*D B f).trace=
      -(vertex B a*vertex B b*vertex B c*vertex B d*vertex B e*vertex B f).trace:=by
  rw [actual_six_trace h B]
  simp only [indexAdj_generator,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Matrix.trace_smul,smul_eq_mul]
  have E:((-Complex.I)^6:ℂ)= -1:=by
    rw [show 6=2*3 by decide,pow_mul,neg_sq,Complex.I_sq]
    norm_num
  calc
    _=(-Complex.I)^6*(vertex B a*vertex B b*vertex B c*vertex B d*vertex B e*vertex B f).trace:=by ring
    _=_:=by rw [E,neg_one_mul]

/-- Trace notation here closes exactly the repeated six
circle labels in source Eq.(2.8); the three sums are the
three actual chord labels. A transpose reverses the
specified pair at that cubic vertex. -/
def sourceA(B:TraceBasis N ι):ℂ:=
  ∑g:ι,∑h:ι,∑i:ι,(vertex B g*vertex B g*vertex B h*(vertex B i)ᵀ*vertex B i*vertex B h).trace
def sourceB(B:TraceBasis N ι):ℂ:=
  ∑g:ι,∑h:ι,∑i:ι,(vertex B g*vertex B h*vertex B g*vertex B i*(vertex B i)ᵀ*(vertex B h)ᵀ).trace
def sourceC(B:TraceBasis N ι):ℂ:=
  ∑g:ι,∑h:ι,∑i:ι,(vertex B g*vertex B h*vertex B i*vertex B g*(vertex B h)ᵀ*(vertex B i)ᵀ).trace

theorem source_A_actual (h:0 < N)(B:TraceBasis N ι):
    sourceA B=(N:ℂ)^3*((N:ℂ)^2-1):=by
  unfold sourceA
  simp_rw [vertex_transpose,Matrix.mul_neg,Matrix.neg_mul,Matrix.trace_neg,←six_vertex_trace h B]
  exact actual_chord_A h B

theorem source_B_actual (h:0 < N)(B:TraceBasis N ι):
    sourceB B= -((N:ℂ)^3*((N:ℂ)^2-1)/2):=by
  unfold sourceB
  simp only [vertex_transpose,Matrix.mul_neg,Matrix.neg_mul,neg_neg]
  simp_rw [show ∀a b c:ι,(vertex B a*vertex B b*vertex B a*vertex B c*vertex B c*vertex B b).trace=
    -(D B a*D B b*D B a*D B c*D B c*D B b).trace by
      intro a b c;rw [six_vertex_trace h B,neg_neg]]
  simp only [Finset.sum_neg_distrib]
  rw [←show chordB B=(∑a:ι,∑b:ι,∑c:ι,(D B a*D B b*D B a*D B c*D B c*D B b).trace) from rfl,
      actual_chord_B h B]

theorem source_C_actual (h:0 < N)(B:TraceBasis N ι):sourceC B=0:=by
  unfold sourceC
  simp only [vertex_transpose,Matrix.mul_neg,Matrix.neg_mul,neg_neg]
  simp_rw [show ∀a b c:ι,(vertex B a*vertex B b*vertex B c*vertex B a*vertex B b*vertex B c).trace=
    -(D B a*D B b*D B c*D B a*D B b*D B c).trace by
      intro a b c;rw [six_vertex_trace h B,neg_neg]]
  simp only [Finset.sum_neg_distrib]
  rw [←show chordC B=(∑a:ι,∑b:ι,∑c:ι,(D B a*D B b*D B c*D B a*D B b*D B c).trace) from rfl,
      actual_chord_C h B,neg_zero]

#print axioms source_A_actual
#print axioms source_B_actual
#print axioms source_C_actual
end AdS5CFT4.Perturbative.SudakovColor
