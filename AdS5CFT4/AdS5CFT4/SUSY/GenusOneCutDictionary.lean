import AdS5CFT4.SUSY.GenusOnePhaseSpace
import AdS5CFT4.SUSY.PenedonesContact

/-! # Fix the common conversion without fitting either cut
For the leading large-N coefficient, λ=4πg_s N, c_planar=N²/4 and
e=1/√λ; finite N uses (N²−1)/4 and is deliberately not substituted.
The tree Penedones conversion for the stripped F/(stu) is 1/32,
whereas the string A⁽⁰⁾ convention carries 2⁶. Its second genus is
multiplied by 2πg_s² [arXiv:1809.10670 (4.3)–(4.5)]. With these
independent dictionary inputs the one-loop factor 64π is fixed.
The S-matrix optical convention here takes lower minus upper, opposite
to the mathematical upper-minus-lower for log(-s). -/
open Real
noncomputable section
namespace AdS5CFT4.SUSY.StringPhase
open StringFlat FlatLimit

def lambda (g N:ℝ):=4*π*g*N
def cp (N:ℝ):=N^2/4
def e (g N:ℝ):=(sqrt (lambda g N))⁻¹
def genusFactor (g N:ℝ):=64*(1/32)/((cp N)*(e g N)^4)/(2*π*g^2)

theorem powers {g N:ℝ}(G:0<g)(Npos:0<N):cp N*(e g N)^4=1/(64*π^2*g^2):=by
  have L:0<lambda g N:=by unfold lambda;positivity
  have S:=sq_sqrt L.le
  have E:(sqrt (lambda g N))^4=(4*π*g*N)^2:=by
    rw [show 4=2*2 by decide,pow_mul,S];rfl
  unfold cp e;rw [inv_pow,E];field_simp <;>norm_num

theorem factor {g N:ℝ}(G:0<g)(Npos:0<N):genusFactor g N=64*π:=by
  unfold genusFactor;rw [powers G Npos];field_simp;ring

def outDisc (g N q:ℝ)(P:ℂ→ℂ)(y:ℝ):=(2*(π:ℂ)*Complex.I)*(genusFactor g N:ℂ)*q*projected P y

theorem actual {g N y:ℝ}(G:0<g)(Npos:0<N)(Y:y≠0)(q:ℝ):
    outDisc g N q headT y= -(2*(π:ℂ)*Complex.I)*(phaseT y q:ℂ) ∧
    outDisc g N (q^2) headB y= -(2*(π:ℂ)*Complex.I)*(phaseB y q:ℂ):=by
  unfold outDisc;rw [factor G Npos,(optical_match Y q).1,(optical_match Y q).2.1]
  push_cast;constructor <;>ring

#print axioms actual
end AdS5CFT4.SUSY.StringPhase
