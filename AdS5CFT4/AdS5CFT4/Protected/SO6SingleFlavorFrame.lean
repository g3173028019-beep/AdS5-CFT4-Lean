import AdS5CFT4.Protected.SO6TracePairKernel
import AdS5CFT4.Protected.TracelessDoubleQuadraticNorm
/-! Exact generator-frame Bargmann isometry to the original
centered matrix oscillator, and the independent embedding of one
flavor into the six-flavor polynomial. This imports the already
measured SU(N) single-flavor Gram without redoing its Wick sums. -/
noncomputable section
namespace AdS5CFT4.Protected.RectangularGram
open Matrix Finset MvPolynomial
open AdS5CFT4.Perturbative.QuarticAdjoint
open AdS5CFT4.Protected.WickReal.Frame
open scoped Classical ComplexConjugate
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]
abbrev MonoP(ι:Type*):=MvPolynomial ι ℂ
def monoField(B:TraceBasis N ι):Matrix (Fin N) (Fin N) (MonoP ι):=
 ∑a:ι,(X a:MonoP ι) • (MvPolynomial.C:ℂ→+*MonoP ι).mapMatrix (eGen B a)
def monoTrace(B:TraceBasis N ι)(k:ℕ):MonoP ι:=(monoField B^k).trace

def genRows(B:TraceBasis N ι)(a:ι)(e:Fin N×Fin N):ℂ:=eGen B a e.2 e.1
lemma genRows_conj(B:TraceBasis N ι)(H:HermitianColor B)(a:ι)(i j:Fin N):
 conj (genRows B a (i,j))=eGen B a i j:=by
 change star (eGen B a j i)=_
 exact congrFun (congrFun (H a) i) j

lemma genRows_orthogonal(B:TraceBasis N ι)(H:HermitianColor B):
 orthogonal (genRows B):=by
 intro a b
 unfold pairing
 rw [Fintype.sum_prod_type]
 simp_rw [genRows_conj B H]
 have E:(∑i:Fin N,∑j:Fin N,eGen B a i j*genRows B b (i,j))=(eGen B a*eGen B b).trace:=rfl
 rw [E,eGen_pair]
 simp [eq_comm]

theorem mono_center_field(B:TraceBasis N ι)(hN:0<N):
 (lift (genRows B)).toRingHom.mapMatrix (monoField B)=
 (AdS5CFT4.Protected.Traceless.project N).toRingHom.mapMatrix (AdS5CFT4.Protected.TraceSplit.mat N):=by
 apply Matrix.ext
 intro i j
 change lift (genRows B) (monoField B i j)=AdS5CFT4.Protected.Traceless.project N (X (i,j))
 unfold monoField
 simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,map_sum,map_mul]
 simp_rw [show ∀c:ℂ,lift (genRows B) (C c:MonoP ι)=C c by intro c;simp [lift]]
 have E(a:ι):lift (genRows B) (X a:MonoP ι)=creation (genRows B a):=aeval_X _ _
 simp_rw [E]
 change (∑a:ι,creation (genRows B a)*C (eGen B a i j))=
   AdS5CFT4.Protected.Traceless.project N (X (i,j))
 unfold creation
 simp_rw [Finset.sum_mul]
 rw [sum_comm]
 have F(e:Fin N×Fin N):
 (∑a:ι,C (genRows B a e)*X e*C (eGen B a i j))=
  C (∑a:ι,eGen B a i j*eGen B a e.2 e.1)*X e:=by
    rw [map_sum,Finset.sum_mul]
    apply sum_congr rfl;intro a _
    unfold genRows;rw [map_mul];ring
 simp_rw [F,eGen_components hN B]
 unfold AdS5CFT4.Protected.Traceless.project
 rw [aeval_X]
 have G(e:Fin N×Fin N):
 C ((if i=e.1∧j=e.2 then (1:ℂ) else 0)-(if i=j∧e.2=e.1 then (N:ℂ)⁻¹ else 0))*X e=
  (if e=(i,j) then X e else 0)-(if i=j∧e.2=e.1 then C ((N:ℂ)⁻¹)*X e else 0):=by
   have F:(i=e.1∧j=e.2)↔e=(i,j):=by rcases e with ⟨a,b⟩;simp [Prod.mk.injEq,eq_comm]
   by_cases H:e=(i,j)
   · have J:=F.mpr H
     by_cases K:i=j∧e.2=e.1
     · simp only [if_pos H,if_pos J,if_pos K,map_sub,map_one,sub_mul,one_mul]
     · simp only [if_pos H,if_pos J,if_neg K,sub_zero,map_one,one_mul]
   · have J:¬(i=e.1∧j=e.2):=fun K=>H (F.mp K)
     by_cases K:i=j∧e.2=e.1
     · simp only [if_neg H,if_neg J,if_pos K,map_sub,map_zero,sub_mul,zero_mul]
     · simp only [if_neg H,if_neg J,if_neg K,sub_zero,map_zero,zero_mul]

 simp_rw [G,sum_sub_distrib]
 rw [show (∑e:Fin N×Fin N,if e=(i,j) then (X e:AdS5CFT4.Protected.OneBridge.P N) else 0)=X (i,j) by simp]
 by_cases H:i=j
 · simp only [H,true_and,if_true,if_pos rfl]
   rw [Fintype.sum_prod_type]
   simp_rw [Finset.sum_ite_eq',mem_univ,ite_true]
   simp [AdS5CFT4.Protected.Traceless.traceCoord,Finset.mul_sum,eq_comm]
 · simp [H]

theorem mono_trace_transport(B:TraceBasis N ι)(hN:0<N)(k:ℕ):
 lift (genRows B) (monoTrace B k)=AdS5CFT4.Protected.OneBridge.tTrace N k:=by
 unfold monoTrace AdS5CFT4.Protected.OneBridge.tTrace AdS5CFT4.Protected.TraceSplit.tr
 rw [AddMonoidHom.map_trace,AddMonoidHom.map_trace]
 change ((lift (genRows B)).toRingHom.mapMatrix (monoField B^k)).trace=
 ((AdS5CFT4.Protected.Traceless.project N).toRingHom.mapMatrix (AdS5CFT4.Protected.TraceSplit.mat N^k)).trace
 rw [map_pow,map_pow,mono_center_field B hN]

def flavorRows(s:Fin 6)(a:ι)(e:Fin 6×ι):ℂ:=if e=(s,a) then 1 else 0
lemma flavorRows_orthogonal(s:Fin 6):orthogonal (flavorRows (ι:=ι) s):=by
 intro a b
 unfold pairing flavorRows
 have E(e:Fin 6×ι):conj (if e=(s,a) then (1:ℂ) else 0)*(if e=(s,b) then 1 else 0)=
   if e=(s,a) then (if a=b then 1 else 0) else 0:=by
    by_cases H:e=(s,a)
    · subst e;by_cases J:a=b <;>simp [J]
    · simp [H]
 simp_rw [E]
 simp [eq_comm]

lemma flavorField(B:TraceBasis N ι)(s:Fin 6):
 (lift (flavorRows s)).toRingHom.mapMatrix (monoField B)=phi B s:=by
 apply Matrix.ext
 intro i j
 change lift (flavorRows s) (monoField B i j)=phi B s i j
 unfold monoField phi
 simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,map_sum,map_mul]
 simp_rw [show ∀c:ℂ,lift (flavorRows (ι:=ι) s) (C c:MonoP ι)=C c by intro c;simp [lift]]
 apply sum_congr rfl;intro a _
 have F:lift (flavorRows (ι:=ι) s) (X a)=x s a:=by
   rw [show lift (flavorRows (ι:=ι) s) (X a)=creation (flavorRows s a) from aeval_X _ _]
   simp [creation,flavorRows,x]
 rw [F]
 rfl

lemma flavorTrace(B:TraceBasis N ι)(s:Fin 6)(k:ℕ):
 lift (flavorRows s) (monoTrace B k)=(phi B s^k).trace:=by
 unfold monoTrace
 rw [AddMonoidHom.map_trace]
 change ((lift (flavorRows s)).toRingHom.mapMatrix (monoField B^k)).trace=_
 rw [map_pow,flavorField]

theorem mono_single_gram(B:TraceBasis N ι)(H:HermitianColor B)(hN:0<N):
 Gaussian.inner (monoTrace B 4) (monoTrace B 4)=4*colDim N*((N:ℂ)^4-6*(N:ℂ)^2+18)/(N:ℂ)^2 ∧
 Gaussian.inner (monoTrace B 4) (monoTrace B 2*monoTrace B 2)=8*colDim N*(2*(N:ℂ)^2-3)/(N:ℂ) ∧
 Gaussian.inner (monoTrace B 2*monoTrace B 2) (monoTrace B 2*monoTrace B 2)=8*colDim N*((N:ℂ)^2+1):=by
 rw [←measured_isometry (genRows B) (genRows_orthogonal B H) (monoTrace B 4) (monoTrace B 4),
   ←measured_isometry (genRows B) (genRows_orthogonal B H) (monoTrace B 4) (monoTrace B 2*monoTrace B 2),
   ←measured_isometry (genRows B) (genRows_orthogonal B H) (monoTrace B 2*monoTrace B 2) (monoTrace B 2*monoTrace B 2)]
 simp only [map_mul,mono_trace_transport B hN]
 exact ⟨AdS5CFT4.Protected.OneBridge.su_norm4 hN,AdS5CFT4.Protected.OneBridge.su_mixed4 hN,AdS5CFT4.Protected.OneBridge.su_double_norm hN⟩

theorem same_flavor_gram(B:TraceBasis N ι)(H:HermitianColor B)(hN:0<N)(s:Fin 6):
 Gaussian.inner (pktA B s s) (pktA B s s)=4*colDim N*((N:ℂ)^4-6*(N:ℂ)^2+18)/(N:ℂ)^2 ∧
 Gaussian.inner (pktA B s s) (pktC B s s)=8*colDim N*(2*(N:ℂ)^2-3)/(N:ℂ) ∧
 Gaussian.inner (pktC B s s) (pktC B s s)=8*colDim N*((N:ℂ)^2+1):=by
 simp_rw [literal_A,literal_C]
 have A:phi B s*phi B s*phi B s*phi B s=phi B s^4:=by noncomm_ring
 simp_rw [A,←flavorTrace B s 4,show phi B s*phi B s=phi B s^2 by rw [pow_two],←flavorTrace B s 2]
 simp_rw [←map_mul,measured_isometry (flavorRows s) (flavorRows_orthogonal s)]
 exact mono_single_gram B H hN

#print axioms genRows_orthogonal
#print axioms mono_center_field
#print axioms mono_single_gram
#print axioms same_flavor_gram
end AdS5CFT4.Protected.RectangularGram
