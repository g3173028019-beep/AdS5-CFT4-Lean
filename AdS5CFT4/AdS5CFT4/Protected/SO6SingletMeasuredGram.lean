import AdS5CFT4.Protected.SO6TwoFlavorMeasuredGram
import AdS5CFT4.Protected.SO6SingleFlavorFrame
import AdS5CFT4.Protected.SO6FlavorSumGram
/-! Full measured finite-N SO(6) singlet scalar quartic Gram
in the same (A,B,C,E) source order as the independently derived
one-loop block. The Wick flavor support counts all six equal
flavor terms and sixty distinct-flavor contributions. -/
noncomputable section
namespace AdS5CFT4.Protected.RectangularGram
open Matrix Finset MvPolynomial
open AdS5CFT4.Perturbative.QuarticAdjoint
open AdS5CFT4.Perturbative.BargmannTransport
open scoped Classical ComplexConjugate
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]

def coeffKind(B:TraceBasis N ι)(k:Fin 4):(Fin 4→ι)→ℂ:=
 ![coeffA B,coeffB B,coeffC B,coeffE B] k
def pktKind(B:TraceBasis N ι)(k:Fin 4)(s t:Fin 6):R ι:=
 weightedPacket (flavors s t) (coeffKind B k)
def singletState(B:TraceBasis N ι)(k:Fin 4):R ι:=totalPacket (coeffKind B k)
def measuredG(B:TraceBasis N ι):Matrix (Fin 4) (Fin 4) ℂ:=
 fun i j=>Gaussian.inner (singletState B i) (singletState B j)

def equalA(N:ℕ):ℂ:=4*colDim N*((N:ℂ)^4-6*(N:ℂ)^2+18)/(N:ℂ)^2
def equalC(N:ℕ):ℂ:=8*colDim N*(2*(N:ℂ)^2-3)/(N:ℂ)
def equalD(N:ℕ):ℂ:=8*colDim N*((N:ℂ)^2+1)
def equalGram(N:ℕ):Matrix (Fin 4) (Fin 4) ℂ:=
 !![equalA N,equalA N,equalC N,equalC N;
    equalA N,equalA N,equalC N,equalC N;
    equalC N,equalC N,equalD N,equalD N;
    equalC N,equalC N,equalD N,equalD N]
def unequalGram(N:ℕ):Matrix (Fin 4) (Fin 4) ℂ:=
 let d:=colDim N
 let n:ℂ:=N
 !![d*(d^2-2*d+9)/n^2,4*d*(2-d)/n^2,4*d^2/n,2*d*(d-1)/n;
    4*d*(2-d)/n^2,2*d*(d^2+5)/n^2,-4*d/n,4*d^2/n;
    4*d^2/n,-4*d/n,4*d^2,4*d;
    2*d*(d-1)/n,4*d^2/n,4*d,2*d*(d+1)]

lemma kind_actual(B:TraceBasis N ι)(s t:Fin 6):
 pktKind B 0 s t=pktA B s t∧pktKind B 1 s t=pktB B s t∧
 pktKind B 2 s t=pktC B s t∧pktKind B 3 s t=pktE B s t:=by
 exact ⟨rfl,rfl,rfl,rfl⟩

lemma kind_symmetric(B:TraceBasis N ι)(k:Fin 4)(s t:Fin 6):pktKind B k s t=pktKind B k t s:=by
 fin_cases k
 · exact (all_pair_symmetry B s t).1
 · exact (all_pair_symmetry B s t).2.1
 · exact (all_pair_symmetry B s t).2.2.1
 · exact (all_pair_symmetry B s t).2.2.2

lemma equal_B(B:TraceBasis N ι)(s:Fin 6):pktB B s s=pktA B s s:=by rw [literal_A,literal_B]
lemma equal_E(B:TraceBasis N ι)(s:Fin 6):pktE B s s=pktC B s s:=by rw [literal_C,literal_E]

lemma equal_reverse(B:TraceBasis N ι)(H:HermitianColor B)(hN:0<N)(s:Fin 6):
 Gaussian.inner (pktC B s s) (pktA B s s)=equalC N:=by
 rw [←inner_conj,(same_flavor_gram B H hN s).2.1]
 unfold equalC colDim
 norm_num [map_mul,map_div₀,map_pow,map_sub,map_add,Complex.conj_ofReal,map_natCast,map_ofNat]
 
theorem actual_equalGram(B:TraceBasis N ι)(H:HermitianColor B)(hN:0<N)(s:Fin 6)(i j:Fin 4):
 Gaussian.inner (pktKind B i s s) (pktKind B j s s)=equalGram N i j:=by
 have A:Gaussian.inner (pktA B s s) (pktA B s s)=equalA N:=(same_flavor_gram B H hN s).1
 have C:Gaussian.inner (pktA B s s) (pktC B s s)=equalC N:=(same_flavor_gram B H hN s).2.1
 have D:Gaussian.inner (pktC B s s) (pktC B s s)=equalD N:=(same_flavor_gram B H hN s).2.2
 have X:=equal_reverse B H hN s
 fin_cases i <;> fin_cases j
 · change Gaussian.inner (pktA B s s) (pktA B s s)=equalA N
   exact A
 · change Gaussian.inner (pktA B s s) (pktB B s s)=equalA N
   rw [equal_B B s]
   exact A
 · change Gaussian.inner (pktA B s s) (pktC B s s)=equalC N
   exact C
 · change Gaussian.inner (pktA B s s) (pktE B s s)=equalC N
   rw [equal_E B s]
   exact C
 · change Gaussian.inner (pktB B s s) (pktA B s s)=equalA N
   rw [equal_B B s]
   exact A
 · change Gaussian.inner (pktB B s s) (pktB B s s)=equalA N
   rw [equal_B B s]
   exact A
 · change Gaussian.inner (pktB B s s) (pktC B s s)=equalC N
   rw [equal_B B s]
   exact C
 · change Gaussian.inner (pktB B s s) (pktE B s s)=equalC N
   rw [equal_B B s]
   rw [equal_E B s]
   exact C
 · change Gaussian.inner (pktC B s s) (pktA B s s)=equalC N
   exact X
 · change Gaussian.inner (pktC B s s) (pktB B s s)=equalC N
   rw [equal_B B s]
   exact X
 · change Gaussian.inner (pktC B s s) (pktC B s s)=equalD N
   exact D
 · change Gaussian.inner (pktC B s s) (pktE B s s)=equalD N
   rw [equal_E B s]
   exact D
 · change Gaussian.inner (pktE B s s) (pktA B s s)=equalC N
   rw [equal_E B s]
   exact X
 · change Gaussian.inner (pktE B s s) (pktB B s s)=equalC N
   rw [equal_B B s]
   rw [equal_E B s]
   exact X
 · change Gaussian.inner (pktE B s s) (pktC B s s)=equalD N
   rw [equal_E B s]
   exact D
 · change Gaussian.inner (pktE B s s) (pktE B s s)=equalD N
   rw [equal_E B s]
   exact D

-- Reverse entries of the measured cross-Gram use conjugate
-- symmetry of the actual Gaussian measure and the independently
-- verified real color contractions, not a self-adjoint D2 ansatz.
theorem actual_unequalGram(B:TraceBasis N ι)(HB:HermitianColor B)(hN:0<N)
 {s t:Fin 6}(H:s≠t)(i j:Fin 4):
 Gaussian.inner (pktKind B i s t) (pktKind B j s t)=unequalGram N i j:=by
 have AB:=pairAB B HB hN H
 have AC:=pairAC B HB hN H
 have AE:=pairAE B HB hN H
 have BC:=pairBC B HB hN H
 have BE:=pairBE B HB hN H
 have CE:=pairCE B hN H
 have BA:Gaussian.inner (pktB B s t) (pktA B s t)=4*colDim N*(2-colDim N)/(N:ℂ)^2:=by
   rw [←inner_conj,AB];norm_num [colDim,map_mul,map_div₀,map_pow,map_sub,map_ofNat,map_natCast]
 have CA:Gaussian.inner (pktC B s t) (pktA B s t)=4*colDim N^2/(N:ℂ):=by
   rw [←inner_conj,AC];norm_num [colDim,map_mul,map_div₀,map_pow,map_sub,map_ofNat,map_natCast]
 have EA:Gaussian.inner (pktE B s t) (pktA B s t)=2*colDim N*(colDim N-1)/(N:ℂ):=by
   rw [←inner_conj,AE];norm_num [colDim,map_mul,map_div₀,map_pow,map_sub,map_ofNat,map_natCast]
 have CB:Gaussian.inner (pktC B s t) (pktB B s t)= -4*colDim N/(N:ℂ):=by
   rw [←inner_conj,BC];norm_num [colDim,map_mul,map_div₀,map_pow,map_sub,map_ofNat,map_natCast,map_neg]
 have EB:Gaussian.inner (pktE B s t) (pktB B s t)=4*colDim N^2/(N:ℂ):=by
   rw [←inner_conj,BE];norm_num [colDim,map_mul,map_div₀,map_pow,map_sub,map_ofNat,map_natCast]
 have EC:Gaussian.inner (pktE B s t) (pktC B s t)=4*colDim N:=by
   rw [←inner_conj,CE];norm_num [colDim,map_mul,map_div₀,map_pow,map_sub,map_ofNat,map_natCast]
 fin_cases i <;> fin_cases j
 · change Gaussian.inner (pktA B s t) (pktA B s t)=colDim N*(colDim N^2-2*colDim N+9)/(N:ℂ)^2
   exact pairAA B HB hN H
 · change Gaussian.inner (pktA B s t) (pktB B s t)=4*colDim N*(2-colDim N)/(N:ℂ)^2
   exact AB
 · change Gaussian.inner (pktA B s t) (pktC B s t)=4*colDim N^2/(N:ℂ)
   exact AC
 · change Gaussian.inner (pktA B s t) (pktE B s t)=2*colDim N*(colDim N-1)/(N:ℂ)
   exact AE
 · change Gaussian.inner (pktB B s t) (pktA B s t)=4*colDim N*(2-colDim N)/(N:ℂ)^2
   exact BA
 · change Gaussian.inner (pktB B s t) (pktB B s t)=2*colDim N*(colDim N^2+5)/(N:ℂ)^2
   exact pairBB B HB hN H
 · change Gaussian.inner (pktB B s t) (pktC B s t)=-4*colDim N/(N:ℂ)
   exact BC
 · change Gaussian.inner (pktB B s t) (pktE B s t)=4*colDim N^2/(N:ℂ)
   exact BE
 · change Gaussian.inner (pktC B s t) (pktA B s t)=4*colDim N^2/(N:ℂ)
   exact CA
 · change Gaussian.inner (pktC B s t) (pktB B s t)=-4*colDim N/(N:ℂ)
   exact CB
 · change Gaussian.inner (pktC B s t) (pktC B s t)=4*colDim N^2
   exact pairCC B hN H
 · change Gaussian.inner (pktC B s t) (pktE B s t)=4*colDim N
   exact CE
 · change Gaussian.inner (pktE B s t) (pktA B s t)=2*colDim N*(colDim N-1)/(N:ℂ)
   exact EA
 · change Gaussian.inner (pktE B s t) (pktB B s t)=4*colDim N^2/(N:ℂ)
   exact EB
 · change Gaussian.inner (pktE B s t) (pktC B s t)=4*colDim N
   exact EC
 · change Gaussian.inner (pktE B s t) (pktE B s t)=2*colDim N*(colDim N+1)
   exact pairEE B hN H

theorem measured_gram_formula(B:TraceBasis N ι)(HB:HermitianColor B)(hN:0<N):
 measuredG B=(6:ℂ) • equalGram N+(60:ℂ) • unequalGram N:=by
 ext i j
 change Gaussian.inner (totalPacket (coeffKind B i)) (totalPacket (coeffKind B j))=_
 rw [total_flavor_gram (coeffKind B i) (coeffKind B j)
      (equalGram N i j) (unequalGram N i j) (kind_symmetric B j)
      (fun s=>actual_equalGram B HB hN s i j)
      (fun s t H=>actual_unequalGram B HB hN H i j)]
 rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply]
 simp only [smul_eq_mul]

#print axioms actual_equalGram
#print axioms actual_unequalGram
#print axioms measured_gram_formula
end AdS5CFT4.Protected.RectangularGram
