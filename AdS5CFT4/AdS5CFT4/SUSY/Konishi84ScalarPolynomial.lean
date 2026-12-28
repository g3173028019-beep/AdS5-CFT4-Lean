import AdS5CFT4.SUSY.Konishi84Auxiliary
import AdS5CFT4.Perturbative.QuarterBPSPhysical
/-! Actual selected scalar quartic descendant. The odd component
laws in the rotated classical N=1 frame, together with the
auxiliary equation, replace Z0 by −4g[X,Y] and kill the two
antichiral spectators. The first classical Konishi descendant
is the separately measured 12g·Tr(Z0[X,Y]). It is linear in Z0;
the following substitution is its exact selected second
variation, NOT an algebra-hom model of Q on arbitrary operators.
All trace operations and finite color identities are literal. -/
noncomputable section
namespace AdS5CFT4.SUSY.Konishi84
open AdS5CFT4.Perturbative
open MvPolynomial Matrix Finset
open scoped Matrix
abbrev TwoPol(N:ℕ):=Pol (Fin N) ℂ
abbrev TwoMat(N:ℕ):=Matrix (Fin N) (Fin N) (TwoPol N)
def Xmat(N:ℕ):TwoMat N:=letter false
def Ymat(N:ℕ):TwoMat N:=letter true
def commField(N:ℕ):TwoMat N:=Xmat N*Ymat N-Ymat N*Xmat N
def selectedReplacement(N:ℕ)(g:ℝ)(i:HolomorphicFterm.Coord (Fin 3) (Fin N)):TwoPol N:=
 if i.1=0 then C (-4*(g:ℂ))*commField N i.2.1 i.2.2
 else if i.1=1 then Xmat N i.2.1 i.2.2 else Ymat N i.2.1 i.2.2
def selectedMap(N:ℕ)(g:ℝ):AdS5CFT4.Protected.KonishiN1.Poly N→+*TwoPol N:=
 eval₂Hom C (selectedReplacement N g)
lemma map_zero_letter(N:ℕ)(g:ℝ):
 (AdS5CFT4.Protected.KonishiN1.letters N 0).map (selectedMap N g)=(C (-4*(g:ℂ)):TwoPol N) • commField N:=by
 ext i j
 simp [AdS5CFT4.Protected.KonishiN1.letters,HolomorphicFterm.letter,Matrix.map_apply,selectedMap,
   selectedReplacement,Matrix.smul_apply,smul_eq_mul]
lemma map_one_letter(N:ℕ)(g:ℝ):
 (AdS5CFT4.Protected.KonishiN1.letters N 1).map (selectedMap N g)=Xmat N:=by
 ext i j
 simp [AdS5CFT4.Protected.KonishiN1.letters,HolomorphicFterm.letter,Matrix.map_apply,selectedMap,selectedReplacement]
lemma map_two_letter(N:ℕ)(g:ℝ):
 (AdS5CFT4.Protected.KonishiN1.letters N 2).map (selectedMap N g)=Ymat N:=by
 ext i j
 simp [AdS5CFT4.Protected.KonishiN1.letters,HolomorphicFterm.letter,Matrix.map_apply,selectedMap,selectedReplacement]
theorem selected_cubic(N:ℕ)(g:ℝ):
 selectedMap N g (AdS5CFT4.Protected.KonishiN1.cubic N)=
 C (-4*(g:ℂ))*Matrix.trace (commField N*commField N):=by
 rw [AdS5CFT4.Protected.KonishiN1.cubic_actual]
 let f:AdS5CFT4.Protected.KonishiN1.Mat N→+*TwoMat N:=(selectedMap N g).mapMatrix
 have E:∀A:AdS5CFT4.Protected.KonishiN1.Mat N,selectedMap N g A.trace=(f A).trace:=by
  intro A;simp [f,Matrix.trace,Matrix.diag_apply,Matrix.map_apply,RingHom.mapMatrix_apply,map_sum]
 rw [E]
 unfold AdS5CFT4.Protected.KonishiN1.bracket
 rw [map_mul f,map_sub f,map_mul f,map_mul f]
 change ((f (AdS5CFT4.Protected.KonishiN1.letters N 0))*
   (f (AdS5CFT4.Protected.KonishiN1.letters N 1)*f (AdS5CFT4.Protected.KonishiN1.letters N 2)-
    f (AdS5CFT4.Protected.KonishiN1.letters N 2)*f (AdS5CFT4.Protected.KonishiN1.letters N 1))).trace=_
 have H0:f (AdS5CFT4.Protected.KonishiN1.letters N 0)=(C (-4*(g:ℂ)):TwoPol N) • commField N:=map_zero_letter N g
 have H1:f (AdS5CFT4.Protected.KonishiN1.letters N 1)=Xmat N:=map_one_letter N g
 have H2:f (AdS5CFT4.Protected.KonishiN1.letters N 2)=Ymat N:=map_two_letter N g
 rw [H0,H1,H2,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
 rfl
def rawDoubleDesc(N:ℕ)(g:ℝ):TwoPol N:=
 selectedMap N g (AdS5CFT4.Protected.KonishiN1.eomDesc N g)
theorem actual_double_scalar_variation(N:ℕ)(g:ℝ):
 rawDoubleDesc N g=C (-48*(g:ℂ)^2)*Matrix.trace (commField N*commField N):=by
 unfold rawDoubleDesc
 rw [AdS5CFT4.Protected.KonishiN1.actual_classical_EOM,map_mul,selected_cubic]
 have E:(selectedMap N g) (C (12*(g:ℂ)))=C (12*(g:ℂ)):=by simp [selectedMap]
 rw [E,←mul_assoc,←map_mul]
 congr 1;ring
def K84(N:ℕ):TwoPol N:=blockFour-alternatingFour
theorem literal_trace_K84(N:ℕ):
 Matrix.trace (commField N*commField N)=(-2:TwoPol N)*K84 N:=by
 let A:=Xmat N
 let B:=Ymat N
 have E1:Matrix.trace ((A*B)*(A*B))=(alternatingFour:TwoPol N):=by
  simp [A,B,Xmat,Ymat,alternatingFour,obs,word,mul_assoc]
 have E2:Matrix.trace ((B*A)*(B*A))=(alternatingFour:TwoPol N):=by
  rw [show (B*A)*(B*A)=B*(A*B*A) by simp [mul_assoc],Matrix.trace_mul_comm]
  simp [A,B,Xmat,Ymat,alternatingFour,obs,word,mul_assoc]
 have E3:Matrix.trace ((A*B)*(B*A))=(blockFour:TwoPol N):=by
  rw [show (A*B)*(B*A)=(A*B*B)*A by simp [mul_assoc],Matrix.trace_mul_comm]
  simp [A,B,Xmat,Ymat,blockFour,obs,word,mul_assoc]
 have E4:Matrix.trace ((B*A)*(A*B))=(blockFour:TwoPol N):=by
  rw [Matrix.trace_mul_comm,E3]
 change Matrix.trace ((A*B-B*A)*(A*B-B*A))=_
 rw [mul_sub,sub_mul,sub_mul,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_sub,E1,E2,E3,E4]
 unfold K84
 ring
theorem actual_84(N:ℕ)(g:ℝ):rawDoubleDesc N g=C (96*(g:ℂ)^2)*K84 N:=by
 rw [actual_double_scalar_variation,literal_trace_K84,←mul_assoc,←map_ofNat C 2,←map_neg,←map_mul]
 congr 1;ring
theorem K84_one_loop(N:ℕ):oneLoop (K84 N)=6*(N:TwoPol N)*K84 N:=by
 unfold K84
 rw [quartic_konishi,Fintype.card_fin]
#print axioms actual_double_scalar_variation
#print axioms literal_trace_K84
#print axioms actual_84
#print axioms K84_one_loop
end AdS5CFT4.SUSY.Konishi84
