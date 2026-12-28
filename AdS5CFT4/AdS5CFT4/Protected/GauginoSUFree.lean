import AdS5CFT4.Protected.GauginoWeylTransfer
import AdS5CFT4.Gauge.AnomalyLedger
/-! Finite SU(N), not U(N), free gaugino bilinear. The adjoint dimension
is the existing kernel-checked trace rank-nullity theorem on actual
colour matrices. In unit orthonormal adjoint frame the two-particle
contraction is thus exact for all positive N. The bilinear has free
scaling dimension 3; this is the same boundary exponent as the light
k=1 complex G3 tower. Completing this operator at interacting coupling
and normalizing its source in the full IIB reduced action are distinct. -/
noncomputable section
namespace AdS5CFT4.Protected.Gaugino
open AdS5CFT4.Gauge.Anomaly
open Complex Real
lemma adjoint_color_cast(N:ℕ)(hN:0<N):((adjointDim N:ℕ):ℂ)=(N:ℂ)^2-1:=by
 have H:=actual_adjoint_rank N hN
 have H':(adjointDim N:ℂ)+1=(N:ℂ)^2:=by exact_mod_cast H
 linear_combination H'
theorem actual_SU_two_point(N:ℕ)(hN:0<N)(x:Fin 4→ℝ)(hx:0<radiusSq x)(A B C D:Fin 4):
 EBra (adjointDim N) A B (transfer (adjointDim N) (propagator x) C D)=
 (((N:ℂ)^2-1)*(kr A C*kr B D+kr A D*kr B C)/(2*(π:ℂ)^4*(radiusSq x:ℂ)^3)) • (1:F (adjointDim N)):=by
 rw [actual_separated_E _ _ hx,adjoint_color_cast N hN]
/-- Selected highest symmetric component has two identical contractions. -/
theorem highest_norm (N:ℕ)(hN:0<N)(x:Fin 4→ℝ)(hx:0<radiusSq x)(A:Fin 4):
 EBra (adjointDim N) A A (transfer (adjointDim N) (propagator x) A A)=
 (((N:ℂ)^2-1)/((π:ℂ)^4*(radiusSq x:ℂ)^3)) • (1:F (adjointDim N)):=by
 rw [actual_SU_two_point N hN x hx]
 congr 1
 simp only [kr,if_true,one_mul]
 have P:(π:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
 have X:(radiusSq x:ℂ)≠0:=by exact_mod_cast hx.ne'
 field_simp [P,X] <;>ring
lemma radius_scale(x:Fin 4→ℝ)(a:ℝ):radiusSq (fun i=>a*x i)=a^2*radiusSq x:=by
 unfold radiusSq
 simp_rw [mul_pow,Finset.mul_sum]
theorem actual_homogeneity(N:ℕ)(hN:0<N)(x:Fin 4→ℝ)(hx:0<radiusSq x)(a:ℝ)(ha:a≠0)(A:Fin 4):
 EBra (adjointDim N) A A (transfer (adjointDim N) (propagator (fun i=>a*x i)) A A)=
 ((a:ℂ)^(-6:ℤ)) • EBra (adjointDim N) A A (transfer (adjointDim N) (propagator x) A A):=by
 have hp:0<radiusSq (fun i=>a*x i):=by rw [radius_scale];positivity
 rw [highest_norm N hN _ hp,highest_norm N hN _ hx,smul_smul,radius_scale]
 congr 1
 push_cast
 rw [zpow_neg]
 have A:(a:ℂ)≠0:=by exact_mod_cast ha
 have P:(π:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
 have X:(radiusSq x:ℂ)≠0:=by exact_mod_cast hx.ne'
 field_simp [A,P,X] <;>ring
end AdS5CFT4.Protected.Gaugino
#print axioms AdS5CFT4.Protected.Gaugino.actual_SU_two_point
#print axioms AdS5CFT4.Protected.Gaugino.actual_homogeneity
