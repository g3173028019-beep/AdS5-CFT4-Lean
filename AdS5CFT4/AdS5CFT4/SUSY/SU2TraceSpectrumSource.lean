import AdS5CFT4.SUSY.SU2TraceSpectrumAlgebra
import AdS5CFT4.Perturbative.SU2TraceBigrade

/-! Exact physical source: the polynomial lower/raise
representation is read after the original arbitrary-color
normal-ordered D₂ vertex acts on the literal matrix trace
polynomial, and only THEN restrict to actual traceless
2×2 matrices. This avoids differentiating a matrix identity
as if it were valid off the trace-free slice. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2TraceSpectrum
open AdS5CFT4.Perturbative AdS5CFT4.Perturbative.SU2Trace BMN
open Finset
open scoped BigOperators
local notation "A₀" => AdS5CFT4.Perturbative.SU2Trace.A
local notation "B₀" => AdS5CFT4.Perturbative.SU2Trace.B
local notation "C₀" => AdS5CFT4.Perturbative.SU2Trace.C

lemma lower_mono (i j k:ℕ):
    lowerOp (fmono i j k)=8*(i:P3)*(k:P3)*fmono (i-1) j (k-1)-
      4*(j.choose 2:P3)*fmono i (j-2) k:=by
  have J:2*(j.choose 2:P3)=(j:P3)*((j-1:ℕ):P3):=by
    exact_mod_cast Nat.two_mul_choose_two j
  simp [lowerOp,dA,dB,dC,fmono,AdS5CFT4.Perturbative.SU2Trace.A,AdS5CFT4.Perturbative.SU2Trace.B,AdS5CFT4.Perturbative.SU2Trace.C,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_pow]
  have E:j-1-1=j-2:=by omega
  rw [E]
  linear_combination 2*(MvPolynomial.X (0:Fin 3):P3)^i*MvPolynomial.X (1:Fin 3)^(j-2)*
    MvPolynomial.X (2:Fin 3)^k*J

lemma pow_euler (x:P3)(n:ℕ):x*((n:P3)*x^(n-1))=(n:P3)*x^n:=by
  cases n with
  | zero=>simp
  | succ n=>simp [pow_succ];ring

lemma degree_mono (i j k:ℕ):degreeOp (fmono i j k)=((i+j+k:ℕ):P3)*fmono i j k:=by
  simp [degreeOp,dA,dB,dC,fmono,AdS5CFT4.Perturbative.SU2Trace.A,AdS5CFT4.Perturbative.SU2Trace.B,AdS5CFT4.Perturbative.SU2Trace.C,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_pow]
  have I:=pow_euler A₀ i
  have J:=pow_euler B₀ j
  have K:=pow_euler C₀ k
  simp only [AdS5CFT4.Perturbative.SU2Trace.A,AdS5CFT4.Perturbative.SU2Trace.B,AdS5CFT4.Perturbative.SU2Trace.C] at I J K
  linear_combination MvPolynomial.X (1:Fin 3)^j*MvPolynomial.X (2:Fin 3)^k*I+
    MvPolynomial.X (0:Fin 3)^i*MvPolynomial.X (2:Fin 3)^k*J+
    MvPolynomial.X (0:Fin 3)^i*MvPolynomial.X (1:Fin 3)^j*K

def traceEmbedding:P3→+*P2:=MvPolynomial.eval₂Hom MvPolynomial.C ![QA,QB,QC]

lemma embedding_mono (i j k:ℕ):traceEmbedding (fmono i j k)=mono i j k:=by
  simp [traceEmbedding,fmono,mono,AdS5CFT4.Perturbative.SU2Trace.A,AdS5CFT4.Perturbative.SU2Trace.B,AdS5CFT4.Perturbative.SU2Trace.C]
lemma embedding_coeff(z:ℂ):traceEmbedding (MvPolynomial.C z)=MvPolynomial.C z:=by
  simp [traceEmbedding]

theorem actual_embedding (p:P3)(X Z:M):
    readAt X Z (traceEmbedding p)=evalRing X Z p:=by
  induction p using MvPolynomial.induction_on' with
  | add f g hf hg=>simp only [map_add,hf,hg]
  | monomial d z=>
    rw [monomial_expr,map_mul,embedding_coeff,embedding_mono,map_mul,eval_mono]
    simp [readAt,evalRing]

lemma physical_add (p q:P3):physicalOp (p+q)=physicalOp p+physicalOp q:=by
  rw [physicalOp,lower_add,mul_add];rfl
lemma physical_scale(z:ℂ)(p:P3):physicalOp (MvPolynomial.C z*p)=MvPolynomial.C z*physicalOp p:=by
  simp only [physicalOp,lower_scale];ring

theorem rank_two_actual_D2 (p:P3)(X Z:M)(hX:X.trace=0)(hZ:Z.trace=0):
    readAt X Z (oneLoop (traceEmbedding p))=evalRing X Z (physicalOp p):=by
  induction p using MvPolynomial.induction_on' with
  | add f g hf hg=>simp only [map_add,oneLoop_add,physical_add,hf,hg]
  | monomial d z=>
    rw [monomial_expr,map_mul,embedding_coeff,embedding_mono,loop_scale,full_monomial,
      physical_scale,physicalOp,lower_mono]
    simp only [map_mul,map_sub,map_natCast,eval_mono,K_at X Z hX hZ]
    simp [readAt,evalRing,discr,AdS5CFT4.Perturbative.SU2Trace.A,AdS5CFT4.Perturbative.SU2Trace.B,AdS5CFT4.Perturbative.SU2Trace.C]

#print axioms lower_mono
#print axioms rank_two_actual_D2
end AdS5CFT4.SUSY.SU2TraceSpectrum
