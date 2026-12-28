import AdS5CFT4.Protected.SO6RadialPowerRows
import AdS5CFT4.Protected.SO6RectangularColorFrame
import Mathlib.Algebra.MvPolynomial.Funext
noncomputable section
namespace AdS5CFT4.Protected.RectangularGram
open Matrix Finset MvPolynomial
open AdS5CFT4.Perturbative.QuarticAdjoint (TraceBasis)
open scoped Classical
abbrev R3:=R (Fin 3)
abbrev MB:=Matrix (Fin 2) (Fin 2) R3
lemma traceless_phi2(B:TraceBasis 2 (Fin 3))(s:Fin 6):(phi B s).trace=0:=by
 unfold phi;rw [Matrix.trace_sum]
 apply sum_eq_zero;intro a _
 rw [Matrix.trace_smul]
 unfold gmat
 change _ • (((( (Real.sqrt 2:ℝ):ℂ) • B.T a).map MvPolynomial.C).trace)=_
 rw [←AddMonoidHom.map_trace,Matrix.trace_smul,B.traceless,smul_zero,map_zero,smul_zero]
/-- Literal tracefree two by two Cayley-Hamilton contraction; no chosen color tensor. -/
theorem actual_rank2_comm(X Y:MB)(hX:X.trace=0)(hY:Y.trace=0):
 ((X*Y-Y*X)*(X*Y-Y*X)).trace=2*((X*Y).trace^2-(X*X).trace*(Y*Y).trace):=by
 have HX:X 1 1= -X 0 0:=by simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_two] at hX;linear_combination hX
 have HY:Y 1 1= -Y 0 0:=by simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_two] at hY;linear_combination hY
 simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_two,Matrix.mul_apply,Matrix.sub_apply,HX,HY]
 ring
lemma frame_K2(B:TraceBasis 2 (Fin 3)):polynomialFrame B SixSinglet.K=(K:R3):=by simp [SixSinglet.K,K,map_sum,frame_pair]
lemma frame_commTrace(B:TraceBasis 2 (Fin 3))(s t:Fin 6):
 polynomialFrame B ((AdS5CFT4.Perturbative.SO6.Gauss.bracket (AdS5CFT4.Perturbative.SO6.Gauss.field (ι:=Fin 2) s) (AdS5CFT4.Perturbative.SO6.Gauss.field t)*AdS5CFT4.Perturbative.SO6.Gauss.bracket (AdS5CFT4.Perturbative.SO6.Gauss.field (ι:=Fin 2) s) (AdS5CFT4.Perturbative.SO6.Gauss.field t)).trace)=2*((T s t:R3)^2-T s s*T t t):=by
 rw [AddMonoidHom.map_trace]
 change ((polynomialFrame B).toRingHom.mapMatrix (_*_)).trace=_
 simp only [AdS5CFT4.Perturbative.SO6.Gauss.bracket,map_mul,map_sub,frame_field]
 rw [actual_rank2_comm _ _ (traceless_phi2 B s) (traceless_phi2 B t),original_phi_pair,original_phi_pair,original_phi_pair]
theorem actual_frame_AB(B:TraceBasis 2 (Fin 3)):polynomialFrame B (SixSinglet.A-SixSinglet.B)=(C4:R3)-E4:=by
 have H:=congrArg (fun p=>polynomialFrame B p) (SixSinglet.comm_trace_sum (ι:=Fin 2))
 simp only [map_sum,map_mul,map_sub,map_ofNat,frame_commTrace,mul_sub,sum_sub_distrib,←mul_sum] at H
 have E:(∑s:Fin 6,∑t:Fin 6,(T s t:R3)^2)=E4:=by simp [E4,pow_two]
 rw [E] at H
 rw [map_sub]
 unfold C4 K
 apply (mul_left_cancel₀ (show (2:R3)≠0 by norm_num))
 linear_combination (norm := ring_nf) H
 rw [←mul_sum,pow_two];ring
/-- The original ambient vertex is pulled back AFTER differentiation to the SU(2) canonical rectangular Gaussian. -/
theorem actual_rank2_power_frame(B:TraceBasis 2 (Fin 3))(m:ℕ):
 polynomialFrame B (SixSinglet.fullVertex (SixSinglet.K^(m+2)))=
 C (24*((m+2:ℕ):ℂ))*(K:R3)^(m+2)+C (12*((m+2:ℕ):ℂ)*((m+1:ℕ):ℂ))*K^m*(C4-E4):=by
 apply MvPolynomial.funext;intro x
 let ψ:SixSinglet.P (Fin 2)→+*ℂ:=(eval x).comp (polynomialFrame B).toRingHom
 have Z(s:Fin 6):ψ (AdS5CFT4.Perturbative.SO6.Gauss.field s).trace=0:=by
   unfold ψ;rw [RingHom.comp_apply,AddMonoidHom.map_trace]
   change eval x (((polynomialFrame B).toRingHom.mapMatrix (AdS5CFT4.Perturbative.SO6.Gauss.field s)).trace)=_
   rw [frame_field,traceless_phi2,map_zero]
 have H:=SixSinglet.actual_K_power_eval m ψ Z
 simp only [ψ,RingHom.comp_apply,Fintype.card_fin,Nat.cast_ofNat] at H
 change eval x (polynomialFrame B (SixSinglet.fullVertex (SixSinglet.K^(m+2))))=12*2*((m+2:ℕ):ℂ)*(eval x (polynomialFrame B SixSinglet.K))^(m+2)+12*((m+2:ℕ):ℂ)*((m+1:ℕ):ℂ)*(eval x (polynomialFrame B SixSinglet.K))^m*eval x (polynomialFrame B (SixSinglet.A-SixSinglet.B)) at H
 rw [frame_K2,actual_frame_AB] at H
 rw [H]
 simp only [map_add,map_mul,map_pow,eval_C]
 ring
def harm4:R3:=2*E4-C4
/-- Exact non-eigenstate radial row, degree l=m+2. H4 is the genuine doubled harmonic (next measured leaf). -/
theorem actual_rank2_radial_decomp(B:TraceBasis 2 (Fin 3))(m:ℕ):
 polynomialFrame B (SixSinglet.fullVertex (SixSinglet.K^(m+2)))=
 C (6*((m+2:ℕ):ℂ)*((m+5:ℕ):ℂ))*(K:R3)^(m+2)-C (6*((m+2:ℕ):ℂ)*((m+1:ℕ):ℂ))*K^m*harm4:=by
 rw [actual_rank2_power_frame]
 simp only [harm4,C4,map_mul,map_add,map_ofNat,map_natCast,Nat.cast_add,pow_add,pow_two]
 ring
#print axioms actual_rank2_comm
#print axioms actual_frame_AB
#print axioms actual_rank2_power_frame
#print axioms actual_rank2_radial_decomp
end AdS5CFT4.Protected.RectangularGram
