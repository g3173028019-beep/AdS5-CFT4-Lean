import AdS5CFT4.Protected.Nonextremal334TraceRead

/-! Literal label-placement factors of the mixed nonextremal
Wick coefficient. The three A and three B terms are actual
cyclically equivalent words. In the quadrilinear vertex four
two-two placements are cyclic adjacent and two alternating.
Thus the coefficient is an actual measured sum of trace words,
not just an isolated graph multiplied by an assumed factor. -/
noncomputable section
namespace AdS5CFT4.Protected.Nonextremal334
open Matrix MeasureTheory
open scoped Classical

def T3{N:ℕ}(A B C:Mat N):ℂ:=Matrix.trace (A*B*C)
def T4{N:ℕ}(A B C D:Mat N):ℂ:=Matrix.trace (A*B*C*D)
lemma rotate3{N:ℕ}(A B C:Mat N):T3 A B C=T3 B C A:=by
 unfold T3
 rw [Matrix.mul_assoc,Matrix.trace_mul_comm]
lemma rotate4{N:ℕ}(A B C D:Mat N):T4 A B C D=T4 B C D A:=by
 unfold T4
 rw [show A*B*C*D=A*(B*C*D) by simp only [Matrix.mul_assoc]]
 exact Matrix.trace_mul_comm _ _

def Awords{N:ℕ}(X:Label N→ℂ):ℂ:=
 T3 (field X 0) (field X 1) (field X 1)+
 T3 (field X 1) (field X 0) (field X 1)+
 T3 (field X 1) (field X 1) (field X 0)
def Bwords{N:ℕ}(X:Label N→ℂ):ℂ:=
 T3 (field X 0)ᴴ (field X 2) (field X 2)+
 T3 (field X 2) (field X 0)ᴴ (field X 2)+
 T3 (field X 2) (field X 2) (field X 0)ᴴ
def Cwords{N:ℕ}(X:Label N→ℂ):ℂ:=
 let Y:=(field X 1)ᴴ
 let Z:=(field X 2)ᴴ
 T4 Y Y Z Z+T4 Y Z Y Z+T4 Y Z Z Y+T4 Z Y Y Z+T4 Z Y Z Y+T4 Z Z Y Y

lemma Awords_read{N:ℕ}(X:Label N→ℂ):Awords X=3*firstTrace X:=by
 unfold Awords firstTrace
 change T3 (field X 0) (field X 1) (field X 1)+
  T3 (field X 1) (field X 0) (field X 1)+T3 (field X 1) (field X 1) (field X 0)=
   3*T3 (field X 0) (field X 1) (field X 1)
 rw [rotate3 (field X 1) (field X 1) (field X 0),rotate3 (field X 1) (field X 0) (field X 1)]
 ring
lemma Bwords_read{N:ℕ}(X:Label N→ℂ):Bwords X=3*secondTrace X:=by
 unfold Bwords secondTrace
 change T3 (field X 0)ᴴ (field X 2) (field X 2)+
  T3 (field X 2) (field X 0)ᴴ (field X 2)+T3 (field X 2) (field X 2) (field X 0)ᴴ=
   3*T3 (field X 0)ᴴ (field X 2) (field X 2)
 rw [rotate3 (field X 2) (field X 2) (field X 0)ᴴ,rotate3 (field X 2) (field X 0)ᴴ (field X 2)]
 ring

lemma Cwords_read{N:ℕ}(X:Label N→ℂ):Cwords X=4*thirdTrace false X+2*thirdTrace true X:=by
 let Y:=(field X 1)ᴴ
 let Z:=(field X 2)ᴴ
 change T4 Y Y Z Z+T4 Y Z Y Z+T4 Y Z Z Y+T4 Z Y Y Z+T4 Z Y Z Y+T4 Z Z Y Y=
  4*T4 Y Y Z Z+2*T4 Y Z Y Z
 have H1:=rotate4 Y Y Z Z
 have H2:=rotate4 Y Z Z Y
 have H3:=rotate4 Z Z Y Y
 have H4:=rotate4 Y Z Y Z
 rw [←H3,←H2,←H1,←H4]
 ring

def measuredPolarization(N:ℕ):ℂ:=∫X:Label N→ℂ,Awords X*Bwords X*Cwords X ∂Gaussian.ensemble (Label N)

theorem actual_full_polarization(N:ℕ):measuredPolarization N=coefficient N:=by
 unfold measuredPolarization coefficient
 simp_rw [Awords_read,Bwords_read,Cwords_read]
 let f:=fun X:Label N→ℂ=>36*(firstTrace X*secondTrace X*thirdTrace false X)
 let g:=fun X:Label N→ℂ=>18*(firstTrace X*secondTrace X*thirdTrace true X)
 have E(X:Label N→ℂ):3*firstTrace X*(3*secondTrace X)*(4*thirdTrace false X+2*thirdTrace true X)=f X+g X:=by unfold f g;ring
 simp_rw [E]
 have hf:Integrable f (Gaussian.ensemble (Label N)):=(actual_trace_L1 N false).const_mul _
 have hg:Integrable g (Gaussian.ensemble (Label N)):=(actual_trace_L1 N true).const_mul _
 rw [integral_add hf hg]
 unfold f g
 rw [integral_const_mul,integral_const_mul,←actual_trace_chart,←actual_trace_chart]
 ring

theorem actual_polarization_read(N:ℕ):measuredPolarization N=36*(N:ℂ)^4+180*(N:ℂ)^2:=by
 rw [actual_full_polarization,exact_coefficient]

#print axioms actual_full_polarization
#print axioms actual_polarization_read
end AdS5CFT4.Protected.Nonextremal334
