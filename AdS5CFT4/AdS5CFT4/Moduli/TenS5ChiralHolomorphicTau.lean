import AdS5CFT4.Moduli.TenS5ChiralHolomorphicAngular
import AdS5CFT4.Moduli.TenS5ChiralTauInverseRead
noncomputable section
namespace AdS5CFT4.Moduli.ChiralHolomorphic
open Finset Complex Matrix AdS5CFT4.Moduli.ChiralTTGeometry
open AdS5CFT4.Moduli.ChiralHermitianGram
open AdS5CFT4.Moduli.ChiralHermitianScalarSource (rA rB)
open AdS5CFT4.Moduli.ChiralHermitianHessian (radial_swap)
open AdS5CFT4.Moduli.ChiralTauInverseRead (radial invQuad read complexC complexPair actual_e6_tau_read)
open scoped BigOperators
/-- Original ordered ij slots, Ψ=α−iβ=√2(X1+iX0), radius L=1.
 BHS 1506.01385 Eqs5.24,5.26 and symmetric exponential coset
 M⁻¹=exp(−X) input. Actual inverse read generic in R already checked. -/
def Rphys(A:AData):Matrix (Axis×Axis) (Axis×Fin 2) ℝ:=fun ij ka=>
 if ka.2=0 then -beta A ka.1 ij.1 ij.2/Real.sqrt 2 else alpha A ka.1 ij.1 ij.2/Real.sqrt 2
lemma actual_r0(A:AData)(y:Vec)(i j:Axis):Real.sqrt 2*radial (Rphys A) y 0 (i,j)= -rB A y i j:=by
 unfold radial rB;rw [mul_sum,←sum_neg_distrib];apply sum_congr rfl;intro k _
 simp [Rphys];field_simp [(Real.sqrt_pos.mpr (by norm_num:0<(2:ℝ))).ne'] <;>ring
lemma actual_r1(A:AData)(y:Vec)(i j:Axis):Real.sqrt 2*radial (Rphys A) y 1 (i,j)=rA A y i j:=by
 unfold radial rA;rw [mul_sum];apply sum_congr rfl;intro k _
 simp [Rphys,show (1:Fin 2)≠0 by decide];field_simp [(Real.sqrt_pos.mpr (by norm_num:0<(2:ℝ))).ne'] <;>ring
lemma actual_Cread(A:AData)(y:Vec)(i j:Axis):complexC (Rphys A) y (i,j)=omega A y i j:=by
 unfold complexC
 rw [show -Real.sqrt 2*radial (Rphys A) y 0 (i,j)= -(Real.sqrt 2*radial (Rphys A) y 0 (i,j)) by ring,actual_r1,actual_r0,actual_omega_read];simp
lemma actual_omega_swap(A:AData)(y:Vec)(i j:Axis):omega A y j i= -omega A y i j:=by
 obtain ⟨R,S⟩:=radial_swap A y i j
 simp_rw [actual_omega_read];rw [R,S];push_cast;ring
lemma complex_pair_double(F:Axis→Axis→ℂ)(sw:∀a b,F a b=F b a)(di:∀a,F a a=0):
 (∑a:Axis,∑b:Axis,F a b)=2*(∑z∈pairs,F z.1 z.2):=by
 unfold pairs;rw [sum_filter,Fintype.sum_prod_type]
 norm_num [Fin.sum_univ_succ]
 simp only [di,sw 1 0,sw 2 0,sw 2 1,sw 3 0,sw 3 1,sw 3 2,sw 4 0,sw 4 1,sw 4 2,sw 4 3,sw 5 0,sw 5 1,sw 5 2,sw 5 3,sw 5 4];ring
lemma actual_pair_read(A:AData)(y:Vec):complexPair (Rphys A) y=radialPair A A y:=by
 unfold complexPair;rw [Fintype.sum_prod_type];simp_rw [actual_Cread]
 have sw (i j:Axis):(omega A y i j)^2=(omega A y j i)^2:=by rw [actual_omega_swap A y i j];ring
 have di (i:Axis):(omega A y i i)^2=0:=by
   have Z:=actual_omega_swap A y i i
   have P:omega A y i i=0:=by linear_combination Z/2
   simp [P]
 have H:=complex_pair_double (fun i j=>(omega A y i j)^2) sw di
 rw [H];unfold radialPair;simp_rw [pow_two];ring
/-- Actual τ coefficient from the inverse SL2 block, now for the
entire retained 10+10 chiral scalar real tangent. -/
theorem actual_tau_read(A:AData)(y:Vec):read (invQuad (Rphys A) y)= -I/4*radialPair A A y:=by
 rw [actual_e6_tau_read,actual_pair_read]
/-- External orthonormal derivative fields all same chirality. At this
order each obeys physical □5 Ω=−3Ω, and internal dω=−3i*ω in outward
orientation. Standard covariant quadratic product rule gives
□5 K=−6K+2K_D. Original unbarred G3 raw contraction factor 3! and
same-curl sign are independently checked in ChiralTauQuadraticEquation.
Physical original τ=i wave EOM is □10 δτ+i G·G/12=0. -/
def dK(B:Fin 5→AData)(sig:Fin 5→ℝ)(y:Vec):ℂ:=∑a:Fin 5,(sig a:ℂ)*radialPair (B a) (B a) y
def rawG(A:AData)(B:Fin 5→AData)(sig:Fin 5→ℝ)(y:Vec):ℂ:=6*(dK B sig y-9*radialPair A A y)
def tauWave(A:AData)(B:Fin 5→AData)(sig:Fin 5→ℝ)(y:Vec):ℂ:= -I/4*(-6*radialPair A A y+2*dK B sig y+sphereLap (qMat A A) y)
theorem actual_general_tau_cancellation(A:AData)(B:Fin 5→AData)(sig:Fin 5→ℝ)(y:Vec):
 tauWave A B sig y+I*rawG A B sig y/12=0:=by
 unfold tauWave rawG;rw [actual_chiral_sphereLap];ring
theorem actual_general_E6_tau(A:AData)(B:Fin 5→AData)(sig:Fin 5→ℝ)(y:Vec):
 read (invQuad (Rphys A) y)= -I/4*radialPair A A y ∧ tauWave A B sig y+I*rawG A B sig y/12=0:=
 ⟨actual_tau_read A y,actual_general_tau_cancellation A B sig y⟩
#print axioms actual_r0
#print axioms actual_r1
#print axioms actual_Cread
#print axioms actual_pair_read
#print axioms actual_tau_read
#print axioms actual_general_E6_tau
end AdS5CFT4.Moduli.ChiralHolomorphic
