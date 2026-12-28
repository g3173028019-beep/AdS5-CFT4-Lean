import AdS5CFT4.Protected.ThreeScalarWickNorm
/-! Literal complex adjoint matrices in trace-normalized Hermitian
generator coordinates. The free separated propagator convention
uses Tr(T_a T_b)=δ_ab and independent unit complex Gaussian
coordinates; no protection of the raw degree-six state is used. -/
noncomputable section
namespace AdS5CFT4.Protected.ThreeScalarGram
open Matrix Finset MeasureTheory
open scoped Classical ComplexConjugate

def adjointField{N d:ℕ}(T:Fin d→Matrix (Fin N) (Fin N) ℂ)
 (x:Fin 3×Fin d→ℂ)(i:Fin 3):Matrix (Fin N) (Fin N) ℂ:=∑a,x (i,a) • T a

lemma literal_tracefree{N d:ℕ}(T:Fin d→Matrix (Fin N) (Fin N) ℂ)
 (ht:∀a,(T a).trace=0)(x:Fin 3×Fin d→ℂ)(i:Fin 3):
 (adjointField T x i).trace=0:=by
 simp [adjointField,trace_sum,trace_smul,ht]

theorem literal_pair{N d:ℕ}(T:Fin d→Matrix (Fin N) (Fin N) ℂ)
 (hn:∀a b,(T a*T b).trace=if a=b then 1 else 0)
 (x:Fin 3×Fin d→ℂ)(i j:Fin 3):
 (adjointField T x i*adjointField T x j).trace=gram d (fun i a=>x (i,a)) i j:=by
 unfold adjointField gram
 simp only [sum_mul,mul_sum,trace_sum,Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul,hn]
 apply sum_congr rfl
 intro a _
 rw [sum_eq_single a]
 · simp [mul_comm]
 · intro b _ h;simp [h]
 · simp

def actualObservable{N d:ℕ}(T:Fin d→Matrix (Fin N) (Fin N) ℂ)(x:Fin 3×Fin d→ℂ):ℂ:=
 (Matrix.of (fun i j:Fin 3=>(adjointField T x i*adjointField T x j).trace)).det

theorem literal_observable{N d:ℕ}(T:Fin d→Matrix (Fin N) (Fin N) ℂ)
 (hn:∀a b,(T a*T b).trace=if a=b then 1 else 0)(x:Fin 3×Fin d→ℂ):
 actualObservable T x=detGram d (fun i a=>x (i,a)):=by
 unfold actualObservable detGram
 congr 1
 ext i j
 exact literal_pair T hn x i j

theorem physical_raw_norm{N:ℕ}(T:Fin (N^2-1)→Matrix (Fin N) (Fin N) ℂ)
 (hn:∀a b,(T a*T b).trace=if a=b then 1 else 0):
 (∫x,conj (actualObservable T x)*actualObservable T x
   ∂Gaussian.ensemble (Fin 3×Fin (N^2-1)))=
 24*((N^2-1:ℕ):ℂ)*(((N^2-1:ℕ):ℂ)-1)*(((N^2-1:ℕ):ℂ)-2):=by
 simp_rw [literal_observable T hn]
 exact actual_raw_norm _

#print axioms literal_tracefree
#print axioms physical_raw_norm
end AdS5CFT4.Protected.ThreeScalarGram
