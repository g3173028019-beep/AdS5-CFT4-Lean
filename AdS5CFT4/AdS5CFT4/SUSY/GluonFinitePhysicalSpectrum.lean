import AdS5CFT4.SUSY.GluonFiniteRankTransfer
import AdS5CFT4.SUSY.GluonFiniteHermitian
/-! Bind the computed primary characteristic polynomial to
the actual finite-N span when N≥4, where the transferred
independent probes establish no redundant trace labels.
The actual positive weighted Gram then rules out complex
eigenvalues of the genuine physical states. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.GluonCollinear
open SL2Finite (Poly)
set_option backward.isDefEq.respectTransparency false
lemma span_add(N:ℕ)(u v:Fin 4→ℂ):gSpan N (u+v)=gSpan N u+gSpan N v:=by
 simp only [gSpan,Pi.add_apply,add_smul,Finset.sum_add_distrib]
lemma span_smul(N:ℕ)(x:ℂ)(v:Fin 4→ℂ):gSpan N (x • v)=x • gSpan N v:=by
 simp only [gSpan,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]
lemma span_sub(N:ℕ)(u v:Fin 4→ℂ):gSpan N (u-v)=gSpan N u-gSpan N v:=by
 simp only [gSpan,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]
lemma actual_matrix{N:ℕ}(hN:0<N)(v:Fin 4→ℂ):
 Hg (gSpan N v)=gSpan N (matrixH (N:ℂ)*ᵥ v):=by
 simp only [gSpan,Fin.sum_univ_four,gStates,Matrix.cons_val_zero,Matrix.cons_val_succ,Hg_add,Hg_scale,
  Hg_Q1 hN,Hg_Q2 hN,Hg_Q3 hN,Hg_Q4 hN,matrixH,Matrix.mulVec, dotProduct,Fin.sum_univ_four]
 norm_num
 simp only [Hg_Q1 hN,Hg_Q2 hN,Hg_Q3 hN,Hg_Q4 hN]
 module
theorem physical_eigen_iff{N:ℕ}(hN:4≤N)(v:Fin 4→ℂ)(x:ℂ):
 Hg (gSpan N v)=x • gSpan N v ↔ matrixH (N:ℂ)*ᵥ v=x • v:=by
 rw [actual_matrix (by omega),←span_smul]
 constructor
 · intro H
   have E:gSpan N (matrixH (N:ℂ)*ᵥ v-x • v)=0:=by rw [span_sub,H,sub_self]
   exact sub_eq_zero.mp (actual_primary_independence hN _ E)
 · intro H;rw [H]
theorem physical_root{N:ℕ}(hN:4≤N)(v:Fin 4→ℂ)(hv:v≠0)(x:ℂ)
 (H:Hg (gSpan N v)=x • gSpan N v):
 x.im=0 ∧ (x-12)*(27*(N:ℂ)^2*x^3-1134*(N:ℂ)^2*x^2+15861*(N:ℂ)^2*x-73874*(N:ℂ)^2-156*x+2028)=0:=by
 have G:gSpan N v≠0:=fun h=>hv (actual_primary_independence hN v h)
 constructor
 · exact actual_eigen_real _ G _ H
 · have E:matrixH (N:ℂ)*ᵥ v=x • v:=(physical_eigen_iff hN v x).1 H
   have L:(x • (1:Matrix (Fin 4) (Fin 4) ℂ)-matrixH (N:ℂ))*ᵥ v=0:=by
      rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,E,sub_self]
   have D:Matrix.det (x • (1:Matrix (Fin 4) (Fin 4) ℂ)-matrixH (N:ℂ))=0:=by
      have J:∃i:Fin 4,v i≠0:=by
        by_contra h;push_neg at h;apply hv;funext i;exact h i
      obtain ⟨i,hi⟩:=J
      exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors L (by simpa using hi)
   have N0:(N:ℂ)≠0:=by exact_mod_cast (show N≠0 by omega)
   rw [char_factor _ _ N0] at D
   exact (div_eq_zero_iff.mp D).resolve_right (mul_ne_zero (by norm_num) (pow_ne_zero 2 N0))
#print axioms actual_matrix
#print axioms physical_eigen_iff
#print axioms physical_root
end AdS5CFT4.SUSY.GluonCollinear
