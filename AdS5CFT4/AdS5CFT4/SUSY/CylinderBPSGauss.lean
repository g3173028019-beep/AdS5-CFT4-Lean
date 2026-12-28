import AdS5CFT4.SUSY.CylinderBPSSquares

/-! The homogeneous time component of the original gauge connection
is nondynamical. Vary the actual covariant velocity D_t X=dot X+[A,X]
by an arbitrary skew-Hermitian connection B. Its exact linear
coefficient is the true Gauss matrix ∑[X_I,P_I], rather than a
separately stipulated diagonal gauge constraint. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.CylinderBPS
open Moduli
open Localization.CommutingCylinder (totalNorm integrated volume3)

def inducedVelocity {N:ℕ}(B:Color N)(X:Scalars N):Scalars N:=fun i=>bracket B (X i)
def gauss {N:ℕ}(X P:Scalars N):Color N:=∑i:Fin 6,bracket (X i) (P i)
lemma gauss_skew {N:ℕ}{X P:Scalars N}(hx:HermitianScalars X)(hp:HermitianScalars P):
 (gauss X P)ᴴ= -(gauss X P):=by
 unfold gauss
 simp [Matrix.conjTranspose_sum,bracket_skew (hx _) (hp _),Finset.sum_neg_distrib]
lemma connection_velocity_hermitian {N:ℕ}{X:Scalars N}(hx:HermitianScalars X){B:Color N}(hb:Bᴴ= -B):
 HermitianScalars (inducedVelocity B X):=by
 intro i
 unfold inducedVelocity bracket
 change (B*X i-X i*B)ᴴ=B*X i-X i*B
 simp [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,hb,(hx i).eq,sub_eq_add_neg,add_comm]
lemma trace_comm_pair {N:ℕ}{X P:Color N}(hp:P.IsHermitian)(B:Color N):
 pair P (bracket B X)=(bracket X P*B).trace.re:=by
 rw [pair_hermitian_trace hp]
 unfold bracket
 congr 1
 rw [mul_sub,sub_mul,Matrix.trace_sub,Matrix.trace_sub]
 congr 1
 · rw [←mul_assoc,Matrix.trace_mul_comm,mul_assoc]
 · rw [←mul_assoc]
theorem gauss_pair {N:ℕ}{X P:Scalars N}(hp:HermitianScalars P)(B:Color N):
 pairing P (inducedVelocity B X)=(gauss X P*B).trace.re:=by
 unfold pairing inducedVelocity gauss
 simp only [trace_comm_pair (hp _),Finset.sum_mul,Matrix.trace_sum,Complex.re_sum]

lemma total_smul {N:ℕ}(t:ℝ)(W:Scalars N):totalNorm ((t:ℂ) • W)=t^2*totalNorm W:=by
 unfold totalNorm
 simp only [Pi.smul_apply,frobeniusSq_real_smul,Finset.mul_sum]
lemma pairing_smul_right {N:ℕ}(t:ℝ)(V W:Scalars N):pairing V ((t:ℂ) • W)=t*pairing V W:=by
 unfold pairing
 simp only [Pi.smul_apply,pair_symm (V _),pair_smul_left,Finset.mul_sum]


theorem connection_exact {N:ℕ}{g:ℝ}(hg:g≠0){X P:Scalars N}(hx:HermitianScalars X)(hp:HermitianScalars P)(B:Color N)(t:ℝ):
 integrated g X (P+(t:ℂ) • inducedVelocity B X)=
 integrated g X P+t*(gauss X P*B).trace.re+t^2*totalNorm (inducedVelocity B X)/2:=by
 rw [Localization.CommutingCylinder.actual_integrated hg hx,Localization.CommutingCylinder.actual_integrated hg hx,
    total_add,total_smul,pairing_smul_right,gauss_pair hp]
 ring
theorem actual_gauss_variation {N:ℕ}{g:ℝ}(hg:g≠0){X P:Scalars N}(hx:HermitianScalars X)(hp:HermitianScalars P)(B:Color N):
 HasDerivAt (fun t:ℝ=>integrated g X (P+(t:ℂ) • inducedVelocity B X)) (gauss X P*B).trace.re 0:=by
 have E:(fun t:ℝ=>integrated g X (P+(t:ℂ) • inducedVelocity B X))=
   fun t:ℝ=>integrated g X P+t*(gauss X P*B).trace.re+t^2*totalNorm (inducedVelocity B X)/2:=funext (connection_exact hg hx hp B)
 rw [E]
 have D:=((hasDerivAt_const (0:ℝ) (integrated g X P)).add ((hasDerivAt_id (0:ℝ)).mul_const (gauss X P*B).trace.re)).add
   (((hasDerivAt_pow 2 (0:ℝ)).mul_const (totalNorm (inducedVelocity B X))).div_const 2)
 convert D using 1 <;> simp <;> (funext t; rfl)

lemma gauss_norm {N:ℕ}{X P:Scalars N}(hx:HermitianScalars X)(hp:HermitianScalars P):
 (gauss X P*gauss X P).trace.re= -frobeniusSq (gauss X P):=by
 have H:=trace_adjoint_mul_self (gauss X P)
 rw [gauss_skew hx hp,neg_mul,Matrix.trace_neg] at H
 have E:=congrArg Complex.re H
 simp at E
 linarith
theorem gauss_iff_stationary {N:ℕ}{g:ℝ}(hg:g≠0){X P:Scalars N}(hx:HermitianScalars X)(hp:HermitianScalars P):
 (∀B:Color N,Bᴴ= -B→HasDerivAt (fun t:ℝ=>integrated g X (P+(t:ℂ) • inducedVelocity B X)) 0 0)↔gauss X P=0:=by
 constructor
 · intro H
   have E:=(H (gauss X P) (gauss_skew hx hp)).unique (actual_gauss_variation hg hx hp (gauss X P))
   rw [gauss_norm hx hp] at E
   apply (frobeniusSq_eq_zero _).mp
   linarith
 · intro H B hB
   have E:=actual_gauss_variation hg hx hp B
   rwa [H,zero_mul,Matrix.trace_zero,Complex.zero_re] at E

theorem rotating_gauss {N:ℕ}(X:Scalars N)(h:∀i j,Commute (X i) (X j)):
 gauss X (rot X)=0:=by
 unfold gauss
 rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
 change bracket (X 0) (rot X 0)+(bracket (X 1) (rot X 1)+∑i:Fin 4,bracket (X i.succ.succ) (rot X i.succ.succ))=_
 rw [rot_zero,rot_one]
 have A:bracket (X 0) (-X 1)=0:=by unfold bracket;rw [mul_neg,neg_mul,(h 0 1).eq,sub_self]
 have B:bracket (X 1) (X 0)=0:=sub_eq_zero.mpr (h 1 0).eq
 rw [A,B]
 simp [rot_other,bracket]
theorem bps_gauss {N:ℕ}{g:ℝ}(hg:g≠0){X P:Scalars N}(hx:HermitianScalars X)(h:energy g X P=charge X P):
 gauss X P=0:=by
 obtain ⟨rfl,_,C⟩:=(exact_bps hg hx P).mp h
 exact rotating_gauss X C
#print axioms connection_exact
#print axioms actual_gauss_variation
#print axioms gauss_iff_stationary
#print axioms bps_gauss
end AdS5CFT4.SUSY.CylinderBPS
