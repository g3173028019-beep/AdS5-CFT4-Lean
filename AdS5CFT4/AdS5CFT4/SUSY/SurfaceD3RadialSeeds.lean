import AdS5CFT4.SUSY.SurfaceD3ProjectionAlgebra
/-! Radial ± eigenspaces of the already solved Poincare KSE.
The physical D3 tilt projector acts on the transformed plus
wave and the minus wave exactly through the *same* constant
seed matrix R E K. Neither tilt nor angular coordinate is
sent to zero. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.SurfaceSUSY

lemma raw_read(σ ψ:ℝ)(τs:M)(v:V16):
 raw σ ψ τs *ᵥ v=ar *ᵥ (w16 τs *ᵥ v)+(σ:ℂ) • (n16 ψ *ᵥ (w16 τs *ᵥ v))+
 (σ:ℂ) • (n16 ψ *ᵥ v)-((σ:ℂ)^2) • (ar *ᵥ v):=by
 rw [raw_identity,add_mul,smul_mul_assoc]
 simp only [Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,←Matrix.mulVec_mulVec]
lemma RW_eval(τs:M)(v:V16):ar *ᵥ (w16 τs *ᵥ v)=w16 τs *ᵥ (ar *ᵥ v):=by
 rw [Matrix.mulVec_mulVec,←W_R,←Matrix.mulVec_mulVec]
lemma NW_eval(τs:M)(ψ:ℝ)(v:V16):w16 τs *ᵥ (n16 ψ *ᵥ v)=n16 ψ *ᵥ (w16 τs *ᵥ v):=by
 rw [Matrix.mulVec_mulVec,W_N,←Matrix.mulVec_mulVec]
lemma RN_eval(ψ:ℝ)(v:V16):ar *ᵥ (n16 ψ *ᵥ v)= -(n16 ψ *ᵥ (ar *ᵥ v)):=by
 rw [Matrix.mulVec_mulVec,R_N,Matrix.neg_mulVec,←Matrix.mulVec_mulVec]
lemma NN_eval(ψ:ℝ)(v:V16):n16 ψ *ᵥ (n16 ψ *ᵥ v)=v:=by
 rw [Matrix.mulVec_mulVec,N_square,Matrix.one_mulVec]
lemma raw_plus(σ ψ:ℝ)(τs:M)(v:V16)(h:ar *ᵥ v=v):
 raw σ ψ τs *ᵥ v=w16 τs *ᵥ v+(σ:ℂ) • (n16 ψ *ᵥ (w16 τs *ᵥ v))+
 (σ:ℂ) • (n16 ψ *ᵥ v)-((σ:ℂ)^2) • v:=by
 rw [raw_read,RW_eval,h]
lemma raw_minus(σ ψ:ℝ)(τs:M)(v:V16)(h:ar *ᵥ v= -v):
 raw σ ψ τs *ᵥ v= -(w16 τs *ᵥ v)+(σ:ℂ) • (n16 ψ *ᵥ (w16 τs *ᵥ v))+
 (σ:ℂ) • (n16 ψ *ᵥ v)+((σ:ℂ)^2) • v:=by
 rw [raw_read,RW_eval,h,Matrix.mulVec_neg,smul_neg,sub_neg_eq_add]
lemma raw_plus_lift(σ ψ:ℝ)(τs:M)(v:V16)(h:ar *ᵥ v=v):
 raw σ ψ τs *ᵥ (v+(σ:ℂ) • (n16 ψ *ᵥ v))=
 (1+(σ:ℂ)^2) • (w16 τs *ᵥ v+(σ:ℂ) • (n16 ψ *ᵥ v)):=by
 have E:ar *ᵥ (n16 ψ *ᵥ v)= -(n16 ψ *ᵥ v):=by rw [RN_eval,h]
 rw [Matrix.mulVec_add,Matrix.mulVec_smul,raw_plus σ ψ τs v h,raw_minus σ ψ τs _ E,
     NW_eval,NN_eval,NN_eval]
 generalize w16 τs *ᵥ v=a
 generalize n16 ψ *ᵥ a=b
 generalize n16 ψ *ᵥ v=c
 module

lemma norm_cosh(u:ℝ):(cosh u:ℂ)^2=1+(sinh u:ℂ)^2:=by
 exact_mod_cast (show cosh u^2=1+sinh u^2 by linarith [Real.cosh_sq_sub_sinh_sq u])
lemma norm_cosh_ne(u:ℝ):(cosh u:ℂ)^2≠0:=pow_ne_zero _ (by exact_mod_cast (Real.cosh_pos u).ne')
lemma norm_action(u ψ:ℝ)(τs:M)(v w:V16):
 surfaceκ16 u ψ τs *ᵥ v=w↔raw (sinh u) ψ τs *ᵥ v=(1+(sinh u:ℂ)^2) • w:=by
 rw [surfaceκ16,Matrix.smul_mulVec,←norm_cosh]
 constructor
 · intro E
   have F:=congrArg (fun a:V16=>((cosh u:ℂ)^2) • a) E
   rwa [smul_smul,mul_inv_cancel₀ (norm_cosh_ne u),one_smul] at F
 · intro E
   rw [E,smul_smul,inv_mul_cancel₀ (norm_cosh_ne u),one_smul]

theorem κ_plus_lift(u ψ:ℝ)(τs:M)(v:V16)(h:ar *ᵥ v=v):
 surfaceκ16 u ψ τs *ᵥ (v+(sinh u:ℂ) • (n16 ψ *ᵥ v))=
 w16 τs *ᵥ v+(sinh u:ℂ) • (n16 ψ *ᵥ v):=by
 rw [norm_action,raw_plus_lift _ _ _ _ h]
theorem κ_plus_lift_fixed(u ψ:ℝ)(τs:M)(v:V16)(h:ar *ᵥ v=v):
 surfaceκ16 u ψ τs *ᵥ (v+(sinh u:ℂ) • (n16 ψ *ᵥ v))=v+(sinh u:ℂ) • (n16 ψ *ᵥ v)
 ↔seedGate τs *ᵥ v=v:=by
 rw [κ_plus_lift u ψ τs v h,seedGate,←Matrix.mulVec_mulVec,RW_eval,h]
 exact ⟨add_right_cancel,fun h=>congrArg (fun a:V16=>a+(sinh u:ℂ) • (n16 ψ *ᵥ v)) h⟩

lemma minus_mismatch(σ ψ:ℝ)(τs:M)(v:V16)(h:ar *ᵥ v= -v):
 raw σ ψ τs *ᵥ v=(σ:ℂ) • (n16 ψ *ᵥ (w16 τs *ᵥ v+v))-
  (w16 τs *ᵥ v+v)+(1+(σ:ℂ)^2) • v:=by
 rw [raw_minus _ _ _ _ h,Matrix.mulVec_add]
 module
theorem κ_minus_fixed(u ψ:ℝ)(τs:M)(v:V16)(h:ar *ᵥ v= -v):
 surfaceκ16 u ψ τs *ᵥ v=v↔seedGate τs *ᵥ v=v:=by
 rw [norm_action,minus_mismatch _ _ _ _ h,seedGate,←Matrix.mulVec_mulVec,RW_eval,h,Matrix.mulVec_neg]
 constructor
 · intro E
   let a:=w16 τs *ᵥ v+v
   have F:(sinh u:ℂ) • (n16 ψ *ᵥ a)-a=0:=by
    apply add_right_cancel (b:=(1+(sinh u:ℂ)^2) • v)
    simpa only [zero_add] using E
   have G:ar *ᵥ a= -a:=by
    unfold a;rw [Matrix.mulVec_add,RW_eval,h,Matrix.mulVec_neg,neg_add]
   have J:=congrArg (fun v:V16=>ar *ᵥ v) (sub_eq_zero.mp F)
   rw [Matrix.mulVec_smul,RN_eval,G,Matrix.mulVec_neg,neg_neg] at J
   have K:a= -a:=(sub_eq_zero.mp F).symm.trans J
   have L:(2:ℂ) • a=0:=by rw [two_smul];nth_rw 2 [K];abel
   have Z:a=0:=(smul_eq_zero.mp L).resolve_left (by norm_num)
   exact (eq_neg_of_add_eq_zero_right Z).symm
 · intro E
   rw [neg_eq_iff_eq_neg.mp E,neg_add_cancel,Matrix.mulVec_zero,smul_zero,sub_zero,zero_add]
#print axioms κ_plus_lift_fixed
#print axioms κ_minus_fixed
end AdS5CFT4.SUSY.IIBSpin.SurfaceSUSY
