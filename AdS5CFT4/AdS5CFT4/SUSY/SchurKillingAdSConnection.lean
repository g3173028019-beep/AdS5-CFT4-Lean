import AdS5CFT4.SUSY.SchurKillingAdSAdjoint
/-! Spin connection on the genuine Lorentzian Poincare-AdS coframe
acts by the correct metric-compatible vector connection on a
spinor bilinear. No assumption that a matrix commutator is already
equal to a spacetime directional derivative. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin
open SpinBilinear
def omegaVector(z:ℝ)(i b:Fin 5):M:=
 ∑a:Fin 5,(omMixed z i a b:ℂ) • gLower a
theorem omega_read(z:ℝ)(i b:Fin 5):
 omegaVector z i b=((η b*de i b/z:ℝ):ℂ) • rGamma-
                   ((de b rid/z:ℝ):ℂ) • gLower i:=by
 rw [←lower_radial]
 fin_cases i<;>fin_cases b<;>
 simp [omegaVector,omMixed,om,η,de,rid,Fin.sum_univ_succ] <;>module
lemma ab_comm(A B C:M):A*B*C-C*(A*B)=A*(B*C+C*B)-(A*C+C*A)*B:=by noncomm_ring
theorem conn_on_gamma(z:ℝ)(i b:Fin 5):
 conn z i*gLower b-gLower b*conn z i=omegaVector z i b:=by
 rw [omega_read]
 by_cases H:i=rid
 · subst i;rw [conn_radial,zero_mul,mul_zero,sub_self]
   by_cases E:rid=b
   · subst b;simp [de,eta_radial,lower_radial]
   · simp [de,E,Ne.symm E]
 · rw [conn_boundary z i H,←lower_radial,
    smul_mul_assoc,mul_smul_comm,←smul_sub,ab_comm,lower_cliff,lower_cliff]
   by_cases E:rid=b<;>by_cases F:i=b
   · exfalso;exact H (F.trans E.symm)
   · subst b
     simp [F,Ne.symm F,eta_radial,de,smul_mul_assoc,mul_smul_comm,smul_smul]
     push_cast;module
   · subst b
     simp [E,H,de,smul_mul_assoc,mul_smul_comm,smul_smul]
     push_cast;module
   · simp [E,F,Ne.symm E,de]
lemma omega_current(z:ℝ)(i b:Fin 5)(u v:V4):
 pair u v (diracH*omegaVector z i b)=∑a:Fin 5,(omMixed z i a b:ℂ)*aCurrent u v a:=by
 unfold omegaVector aCurrent
 simp_rw [Finset.mul_sum,mul_smul_comm,pair_sum,pair_smul]
lemma spin_connection_terms(z:ℝ)(i b:Fin 5)(u v:V4):
 aCurrent (conn z i *ᵥ u) v b+aCurrent u (conn z i *ᵥ v) b=
 -∑a:Fin 5,(omMixed z i a b:ℂ)*aCurrent u v a:=by
 unfold aCurrent at ⊢
 rw [left_mul,right_mul,←mul_assoc,conn_dirac,neg_mul,pair_neg,add_comm,←sub_eq_add_neg,
     ←pair_sub,mul_assoc]
 rw [show diracH*conn z i*gLower b=diracH*(conn z i*gLower b) by noncomm_ring,←mul_sub]
 have E:gLower b*conn z i-conn z i*gLower b= -(omegaVector z i b):=by
  rw [←conn_on_gamma];noncomm_ring
 rw [E,mul_neg,pair_neg]
 exact congrArg Neg.neg (omega_current z i b u v)
def frameCurrentJet(z:ℝ)(i b:Fin 5)(u v du dv:V4):ℂ:=
 aCurrent du v b+aCurrent u dv b-
 (∑a:Fin 5,(omMixed z i a b:ℂ)*aCurrent u v a)
theorem actual_vector_jet(L z:ℝ)(i b:Fin 5)(u v du dv:V4):
 aCurrent (aJet L z i u du) v b+aCurrent u (aJet L z i v dv) b=
 ((z/L:ℝ):ℂ)*frameCurrentJet z i b u v du dv:=by
 unfold aJet frameCurrentJet
 have A(w w' v:V4)(c:ℝ):aCurrent (c • (w+w')) v b=
  (c:ℂ)*(aCurrent w v b+aCurrent w' v b):=by
   unfold aCurrent
   rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),pair_left_smul,pair_left_add]
   simp
 have B(u w w':V4)(c:ℝ):aCurrent u (c • (w+w')) b=
  (c:ℂ)*(aCurrent u w b+aCurrent u w' b):=by
   unfold aCurrent
   rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),pair_right_smul,pair_right_add]
   change (c:ℂ)*(pair u w (diracH*gLower b)+pair u w' (diracH*gLower b))=
     (c:ℂ)*(pair u w (diracH*gLower b)+pair u w' (diracH*gLower b))
   rfl
 rw [A,B]
 have E:=spin_connection_terms z i b u v
 linear_combination ((z/L:ℝ):ℂ)*E
#print axioms omega_read
#print axioms conn_on_gamma
#print axioms spin_connection_terms
#print axioms actual_vector_jet
end AdS5CFT4.SUSY.IIBSpin
