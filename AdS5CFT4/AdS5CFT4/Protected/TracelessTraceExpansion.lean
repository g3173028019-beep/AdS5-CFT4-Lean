import AdS5CFT4.Protected.TracelessFlavorTrace
import AdS5CFT4.Protected.GiantHHLLightNorms
import Mathlib.Data.Nat.Choose.Sum

/-! Exact binomial expansion of literal centered trace powers.
The pure matrix binomial lemma was already developed in CenterTraceLetters;
extract it with the lightweight actual trace definitions here instead of
rebuilding its unrelated old all-Young/LLM dependency closure. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open Matrix MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (mat tr)
open AdS5CFT4.Protected.GiantHHL.Color (linearTrace zeroTrace)
open scoped Classical

lemma trace_matrix_binomial{R:Type*}[CommRing R]{N:ℕ}(A:Matrix (Fin N) (Fin N) R)(c:R)(k:ℕ):
 ((A+c • 1)^k).trace=∑j∈range (k+1),(A^j).trace*c^(k-j)*(k.choose j:R):=by
 have h:Commute A (c • (1:Matrix (Fin N) (Fin N) R)):=(Commute.one_right A).smul_right c
 rw [h.add_pow,Matrix.trace_sum]
 apply sum_congr rfl;intro j _
 rw [←nsmul_eq_mul' (A^j*(c • (1:Matrix (Fin N) (Fin N) R))^(k-j))]
 have T (d:ℕ)(B:Matrix (Fin N) (Fin N) R):(d • B).trace=d • B.trace:=map_nsmul (Matrix.traceAddMonoidHom (Fin N) R) d B
 rw [T];simp [smul_pow,mul_smul_comm,Matrix.trace_smul,nsmul_eq_mul] <;> ring

lemma tMat_expand(N:ℕ):tMat N=mat N+(-(C ((N:ℂ)⁻¹)*tr N 1)) • 1:=by
 apply Matrix.ext;intro i j
 change Traceless.project N (X (i,j))=_
 rw [Traceless.project,aeval_X,AdS5CFT4.Protected.GiantHHL.Color.linearTrace]
 by_cases h:i=j
 · subst j;simp [Traceless.traceCoord,mat,sub_eq_add_neg]
 · simp [Traceless.traceCoord,mat,Matrix.one_apply_ne h,h]

theorem tTrace_expand(N k:ℕ):tTrace N k=∑j∈range (k+1),tr N j*(-(C ((N:ℂ)⁻¹)*tr N 1))^(k-j)*(k.choose j:P N):=by
 rw [tTrace_as_trace,tMat_expand,trace_matrix_binomial]
 rfl

lemma center_unit{N:ℕ}(hN:0<N):C (N:ℂ)*C ((N:ℂ)⁻¹)=(1:P N):=by
 rw [←map_mul,mul_inv_cancel₀ (show (N:ℂ)≠0 by exact_mod_cast hN.ne'),map_one]

lemma t2{N:ℕ}(hN:0<N):tTrace N 2=tr N 2-C ((N:ℂ)⁻¹)*tr N 1^2:=by
 rw [tTrace_expand, sum_range_succ,sum_range_succ,sum_range_succ, sum_range_zero,zeroTrace]
 norm_num [map_ofNat,map_natCast,Nat.choose]
 have U:((N:P N))*C ((N:ℂ)⁻¹)=1:=by simpa only [map_natCast] using center_unit hN
 linear_combination (C ((N:ℂ)⁻¹)*tr N 1^2)*U
lemma t3{N:ℕ}(hN:0<N):tTrace N 3=tr N 3-(C (3:ℂ)*C ((N:ℂ)⁻¹))*tr N 1*tr N 2+(C (2:ℂ)*C ((N:ℂ)⁻¹)^2)*tr N 1^3:=by
 rw [tTrace_expand,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero,zeroTrace]
 norm_num [map_ofNat,map_natCast,Nat.choose]
 have U:((N:P N))*C ((N:ℂ)⁻¹)=1:=by simpa only [map_natCast] using center_unit hN
 linear_combination (-(C ((N:ℂ)⁻¹))^2*tr N 1^3)*U
lemma t4{N:ℕ}(hN:0<N):tTrace N 4=tr N 4-(C (4:ℂ)*C ((N:ℂ)⁻¹))*tr N 1*tr N 3+(C (6:ℂ)*C ((N:ℂ)⁻¹)^2)*tr N 1^2*tr N 2-(C (3:ℂ)*C ((N:ℂ)⁻¹)^3)*tr N 1^4:=by
 rw [tTrace_expand,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero,zeroTrace]
 norm_num [map_ofNat,map_natCast,Nat.choose]
 have U:((N:P N))*C ((N:ℂ)⁻¹)=1:=by simpa only [map_natCast] using center_unit hN
 linear_combination ((C ((N:ℂ)⁻¹))^3*tr N 1^4)*U

#print axioms tTrace_expand
#print axioms t4
end AdS5CFT4.Protected.OneBridge
