import AdS5CFT4.Perturbative.SudakovAdjointSandwich

/-! The actual adjoint triple-chord word traces on
finite color matrices. The fully crossing word is
not an independently assigned invariant: commute its
two middle generators, use the sandwich identity on
the genuine commutator, and cancel the surviving
crossed and adjacent two-chord periods exactly. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SudakovColor
open Matrix Finset
open AdS5CFT4.Perturbative.AdjointBox AdS5CFT4.Perturbative.QuarticAdjoint
open AdS5CFT4.Perturbative.ThermalHard
open scoped BigOperators
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]

abbrev D (B:TraceBasis N ι)(a:ι):K N:=insertion (B.T a)

theorem trace_sandwich (h:0 < N)(B:TraceBasis N ι)(U W:K N)(X:M N):
    (∑a:ι,(U*D B a*insertion X*D B a*W).trace)=
      ((N:ℂ)/2)*(U*insertion X*W).trace:=by
  have E(a:ι):U*D B a*insertion X*D B a*W=U*(D B a*insertion X*D B a)*W:=by
    simp only [Matrix.mul_assoc]
  simp_rw [E]
  rw [←Matrix.trace_sum,←Matrix.sum_mul,←Matrix.mul_sum,actual_adjoint_sandwich h B,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]

theorem trace_adjacent (h:0 < N)(B:TraceBasis N ι)(U:K N)(X:M N):
    (∑a:ι,(U*D B a*D B a*insertion X).trace)=
      (N:ℂ)*(U*insertion X).trace:=by
  have E(a:ι):U*D B a*D B a*insertion X=U*(D B a*D B a)*insertion X:=by
    simp only [Matrix.mul_assoc]
  simp_rw [E]
  rw [←Matrix.trace_sum,←Matrix.sum_mul,←Matrix.mul_sum,Matrix.mul_assoc]
  change (U*(quad B*insertion X)).trace=_
  rw [quad_left h B,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]

def pairAdjacent (B:TraceBasis N ι):ℂ:=∑a:ι,∑b:ι,(D B a*D B a*D B b*D B b).trace
def pairCrossed (B:TraceBasis N ι):ℂ:=∑a:ι,∑b:ι,(D B a*D B b*D B a*D B b).trace

theorem adjacent_two_chord (h:0 < N)(B:TraceBasis N ι):
    pairAdjacent B=(N:ℂ)^2*((N:ℂ)^2-1):=by
  unfold pairAdjacent
  have E(a:ι):(∑b:ι,(D B a*D B a*D B b*D B b).trace)=
      (N:ℂ)*(D B a*D B a).trace:=by
    simp only [Matrix.mul_assoc]
    rw [←Matrix.trace_sum,←Matrix.mul_sum,←Matrix.mul_sum]
    change (D B a*(D B a*quad B)).trace=_
    rw [quad_right h B,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  simp_rw [E]
  rw [←mul_sum,actual_sum_square_trace h B]
  ring

theorem crossed_two_chord (h:0 < N)(B:TraceBasis N ι):
    pairCrossed B=(N:ℂ)^2*((N:ℂ)^2-1)/2:=by
  unfold pairCrossed
  rw [sum_comm]
  have E(b:ι):(∑a:ι,(D B a*D B b*D B a*D B b).trace)=
      ((N:ℂ)/2)*(D B b*D B b).trace:=by
    simpa only [Matrix.one_mul] using trace_sandwich h B 1 (D B b) (B.T b)
  simp_rw [E]
  rw [←mul_sum,actual_sum_square_trace h B]
  ring

def chordA(B:TraceBasis N ι):ℂ:=
  ∑a:ι,∑b:ι,∑c:ι,(D B a*D B a*D B b*D B c*D B c*D B b).trace
def chordB(B:TraceBasis N ι):ℂ:=
  ∑a:ι,∑b:ι,∑c:ι,(D B a*D B b*D B a*D B c*D B c*D B b).trace
def chordC(B:TraceBasis N ι):ℂ:=
  ∑a:ι,∑b:ι,∑c:ι,(D B a*D B b*D B c*D B a*D B b*D B c).trace

theorem actual_chord_A (h:0 < N)(B:TraceBasis N ι):
    chordA B=(N:ℂ)^3*((N:ℂ)^2-1):=by
  unfold chordA
  simp_rw [trace_adjacent h B (D B _*D B _*D B _) (B.T _)]
  simp only [←mul_sum]
  change (N:ℂ)*pairAdjacent B=_
  rw [adjacent_two_chord h B]
  ring

theorem actual_chord_B (h:0 < N)(B:TraceBasis N ι):
    chordB B=(N:ℂ)^3*((N:ℂ)^2-1)/2:=by
  unfold chordB
  simp_rw [trace_adjacent h B (D B _*D B _*D B _) (B.T _)]
  simp only [←mul_sum]
  change (N:ℂ)*pairCrossed B=_
  rw [crossed_two_chord h B]
  ring

theorem chord_commute_correction (B:TraceBasis N ι)(a b c:ι):
    (D B a*D B b*D B c*D B a*D B b*D B c).trace=
      (D B a*D B b*D B a*D B c*D B b*D B c).trace+
      (D B a*D B b*insertion (bracket (B.T c) (B.T a))*D B b*D B c).trace:=by
  rw [insertion_bracket]
  simp only [Matrix.mul_assoc,mul_sub,sub_mul,Matrix.trace_sub]
  ring

theorem actual_chord_C (h:0 < N)(B:TraceBasis N ι):chordC B=0:=by
  unfold chordC
  simp_rw [chord_commute_correction,sum_add_distrib]
  have A:(∑a:ι,∑b:ι,∑c:ι,(D B a*D B b*D B a*D B c*D B b*D B c).trace)=
      ((N:ℂ)/2)*pairCrossed B:=by
    rw [sum_comm]
    conv_lhs =>
      enter [2,b]
      rw [sum_comm]
    have E(b c:ι):(∑a:ι,(D B a*D B b*D B a*D B c*D B b*D B c).trace)=
        ((N:ℂ)/2)*(D B b*D B c*D B b*D B c).trace:=by
      simpa only [Matrix.one_mul,Matrix.mul_assoc] using
        trace_sandwich h B 1 (D B c*D B b*D B c) (B.T b)
    simp_rw [E]
    simp only [←mul_sum]
    rfl
  have C:(∑a:ι,∑b:ι,∑c:ι,(D B a*D B b*insertion (bracket (B.T c) (B.T a))*D B b*D B c).trace)=
      ((N:ℂ)/2)*(pairCrossed B-pairAdjacent B):=by
    conv_lhs =>
      enter [2,a]
      rw [sum_comm]
    simp_rw [trace_sandwich h B (D B _) (D B _) (bracket (B.T _) (B.T _)),insertion_bracket,
      Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub]
    simp only [←mul_sum,sum_sub_distrib,Matrix.mul_assoc,pairCrossed,pairAdjacent]
  rw [A,C,crossed_two_chord h B,adjacent_two_chord h B]
  ring

#print axioms actual_chord_A
#print axioms actual_chord_B
#print axioms actual_chord_C
end AdS5CFT4.Perturbative.SudakovColor
