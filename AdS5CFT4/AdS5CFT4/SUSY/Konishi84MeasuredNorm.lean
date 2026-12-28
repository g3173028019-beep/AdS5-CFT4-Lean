import AdS5CFT4.SUSY.Konishi84ScalarPolynomial
import AdS5CFT4.Protected.KonishiN1PrimaryWick
/-! Actual finite-color quartic norm and orthogonality. Reuse the
independently wired [2,0,2] color Gram and previous primary norm;
do not redo the two-flavor one-loop diagonalization or cubic
Konishi calculation. The quartic commutator trace is invariant
under both scalar shifts of either matrix, retaining SU color. -/
noncomputable section
namespace AdS5CFT4.SUSY.Konishi84
open AdS5CFT4.Perturbative Quarter AdS5CFT4.Protected
open AdS5CFT4.Protected.Gaussian (inner)
open Matrix MvPolynomial Finset
open scoped ComplexConjugate
theorem K84_wiring(N:ℕ):rename (Quarter.embed N) (K84 N)=wiredK N:=by
 have A:rename (Quarter.embed N) (blockFour:TwoPol N)=basis N 2:=trace_is_wiring N 2
 have B:rename (Quarter.embed N) (alternatingFour:TwoPol N)=basis N 3:=trace_is_wiring N 3
 rw [K84,map_sub,A,B]
 simp [wiredK,wiredPacket,kC,Fin.sum_univ_succ]
 ring
theorem K84_norm(N:ℕ):inner (K84 N) (K84 N)=3*(N:ℂ)^2*((N:ℂ)^2-1):=by
 rw [←BargmannTransport.gaussian_rename_isometry (Quarter.embed N),K84_wiring]
 exact wired_K_norm N
theorem protected_orthogonal84(N:ℕ):inner (physicalP N) (K84 N)=0:=by
 have E:rename (Quarter.embed N) (physicalP N)=wiredP N:=by
  simp [physicalP,wiredP,wiredPacket,map_sum,map_mul,rename_C,trace_is_wiring]
 rw [←BargmannTransport.gaussian_rename_isometry (Quarter.embed N),E,K84_wiring]
 exact wired_P_K_orthogonal N
theorem K84_nonzero{N:ℕ}(hn:1<N):K84 N≠0:=by
 intro E
 have H:=K84_norm N
 rw [E] at H
 have Z:inner (0:TwoPol N) 0=0:=by simp [Gaussian.inner_coeff]
 rw [Z] at H
 have V:(1:ℝ)<N:=by exact_mod_cast hn
 have P:0<3*(N:ℝ)^2*((N:ℝ)^2-1):=by
  have Q:0<(N:ℝ)^2-1:=by nlinarith
  positivity
 have F:=congrArg Complex.re H
 rw [show (3*(N:ℂ)^2*((N:ℂ)^2-1))=((3*(N:ℝ)^2*((N:ℝ)^2-1):ℝ):ℂ) by push_cast;rfl] at F
 simp only [Complex.zero_re,Complex.ofReal_re] at F
 linarith
theorem comm_center_indep{N:ℕ}(X Y:TwoMat N)(s t:TwoPol N):
 (X-Matrix.scalar _ s)*(Y-Matrix.scalar _ t)-(Y-Matrix.scalar _ t)*(X-Matrix.scalar _ s)=X*Y-Y*X:=by
 exact AdS5CFT4.Perturbative.bracket_sub_scalar X Y s t (fun _ _=>mul_comm _ _) (fun _ _=>mul_comm _ _) (mul_comm _ _)
theorem quartic_center_indep{N:ℕ}(X Y:TwoMat N)(s t:TwoPol N):
 Matrix.trace (((X-Matrix.scalar _ s)*(Y-Matrix.scalar _ t)-(Y-Matrix.scalar _ t)*(X-Matrix.scalar _ s))^2)=
 Matrix.trace ((X*Y-Y*X)^2):=by rw [comm_center_indep]
theorem actual_84_norm(N:ℕ)(g:ℝ):
 inner (rawDoubleDesc N g) (rawDoubleDesc N g)=27648*(g:ℂ)^4*(N:ℂ)^2*((N:ℂ)^2-1):=by
 rw [actual_84,←BargmannTransport.inner_conj,PPWave.gram_scalar_right,map_mul,BargmannTransport.inner_conj,PPWave.gram_scalar_right,K84_norm]
 simp [map_mul,map_pow,Complex.conj_ofReal]
 rw [show (starRingEnd ℂ) (96:ℂ)=96 from map_ofNat _ _]
 ring
def ratio84(N:ℕ)[Nonempty (Fin N)](g κ:ℝ):ℝ:=
 (inner (rawDoubleDesc N g) (rawDoubleDesc N g)).re*κ^4/
 ((AdS5CFT4.Protected.KonishiN1.primaryGram N).re*κ^2)
theorem true_ratio84(N:ℕ)[Nonempty (Fin N)](hn:1<N)(g κ:ℝ)(hκ:0<κ):
 ratio84 N g κ=9216*g^4*(N:ℝ)^2*κ^2:=by
 unfold ratio84
 rw [actual_84_norm,AdS5CFT4.Protected.KonishiN1.actual_primary_gram]
 have E:27648*(g:ℂ)^4*(N:ℂ)^2*((N:ℂ)^2-1)=
   ((27648*g^4*(N:ℝ)^2*((N:ℝ)^2-1):ℝ):ℂ):=by push_cast;rfl
 have F:3*((N:ℂ)^2-1)=((3*((N:ℝ)^2-1):ℝ):ℂ):=by push_cast;rfl
 rw [E,F]
 simp only [Complex.ofReal_re]
 have V:(1:ℝ)<N:=by exact_mod_cast hn
 have P:((N:ℝ)^2-1)≠0:=by nlinarith
 field_simp [hκ.ne',P]
 ring
theorem normalized_weak_polynomial(N:ℕ){g:ℝ}(hg:g≠0):
 C (((g:ℂ)^2)⁻¹)*rawDoubleDesc N g=C 96*K84 N:=by
 rw [actual_84,←mul_assoc,←map_mul]
 have G:(g:ℂ)≠0:=by exact_mod_cast hg
 congr 1
 field_simp [G]
#print axioms K84_norm
#print axioms protected_orthogonal84
#print axioms quartic_center_indep
#print axioms actual_84_norm
#print axioms true_ratio84
#print axioms normalized_weak_polynomial
end AdS5CFT4.SUSY.Konishi84
