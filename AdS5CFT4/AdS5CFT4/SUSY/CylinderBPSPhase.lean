import AdS5CFT4.SUSY.CylinderBPSGauss

/-! Actual canonical one-form and symplectic form on the selected
rotating, spatially homogeneous half-BPS scalar branch. Pull back
the original canonical momentum P=rot X to two Hermitian matrices.
The two-form is derived by actual directional differentiation of
the one-form, and its gauge-orbit degeneracy follows from the
linearized commuting condition. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.CylinderBPS
open Moduli

def plane {N:ℕ}(A B:Color N):Scalars N:=Fin.cases A (Fin.cases B (fun _=>0))
lemma plane_zero {N:ℕ}(A B:Color N):plane A B 0=A:=rfl
lemma plane_one {N:ℕ}(A B:Color N):plane A B 1=B:=rfl
lemma plane_other {N:ℕ}(A B:Color N)(i:Fin 4):plane A B i.succ.succ=0:=rfl
lemma plane_hermitian {N:ℕ}{A B:Color N}(ha:A.IsHermitian)(hb:B.IsHermitian):HermitianScalars (plane A B):=by
 intro i
 refine Fin.cases ha (fun j=>Fin.cases hb (fun k=>by simp [plane]) j) i
lemma plane_commute {N:ℕ}{A B:Color N}(h:Commute A B):∀i j,Commute (plane A B i) (plane A B j):=by
 intro i j
 refine Fin.cases ?_ (fun k=>Fin.cases ?_ (fun l=>?_) k) i
 · refine Fin.cases ?_ (fun k=>Fin.cases ?_ (fun l=>?_) k) j
   · exact Commute.refl _
   · exact h
   · change Commute A 0;simp
 · refine Fin.cases ?_ (fun k=>Fin.cases ?_ (fun l=>?_) k) j
   · exact h.symm
   · exact Commute.refl _
   · change Commute B 0;simp
 · change Commute 0 (plane A B j);simp
lemma rot_plane {N:ℕ}(A B:Color N):rot (plane A B)=plane (-B) A:=by
 funext i
 refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>?_) j) i <;>rfl
lemma plane_pair {N:ℕ}(A B U V:Color N):pairing (plane A B) (plane U V)=pair A U+pair B V:=by
 unfold pairing
 rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
 change pair A U+(pair B V+∑i:Fin 4,pair (plane A B i.succ.succ) (plane U V i.succ.succ))=_
 simp [plane_other,pair_zero_left]
theorem plane_bps {N:ℕ}{g:ℝ}(hg:g≠0){A B:Color N}(ha:A.IsHermitian)(hb:B.IsHermitian)(h:Commute A B):
 energy g (plane A B) (plane (-B) A)=charge (plane A B) (plane (-B) A):=by
 apply (exact_bps hg (plane_hermitian ha hb) _).mpr
 exact ⟨(rot_plane A B).symm,plane_other A B,plane_commute h⟩

/-- Real canonical one-form on full phase space. -/
def theta {N:ℕ}(P U:Scalars N):ℝ:=pairing P U
def reducedTheta {N:ℕ}(A B U V:Color N):ℝ:= -pair B U+pair A V
theorem theta_pullback {N:ℕ}(A B U V:Color N):
 theta (rot (plane A B)) (plane U V)=reducedTheta A B U V:=by
 rw [rot_plane,theta,plane_pair,pair_neg_left,reducedTheta]
lemma theta_affine {N:ℕ}(A B U V C D:Color N)(t:ℝ):
 reducedTheta (A+(t:ℂ) • U) (B+(t:ℂ) • V) C D=
 reducedTheta A B C D+t*reducedTheta U V C D:=by
 unfold reducedTheta
 rw [pair_add_left,pair_add_left,pair_smul_left,pair_smul_left]
 ring
theorem theta_actual_deriv {N:ℕ}(A B U V C D:Color N):
 HasDerivAt (fun t:ℝ=>reducedTheta (A+(t:ℂ) • U) (B+(t:ℂ) • V) C D)
 (reducedTheta U V C D) 0:=by
 simp_rw [theta_affine]
 simpa using ((hasDerivAt_id (0:ℝ)).mul_const (reducedTheta U V C D)).const_add (reducedTheta A B C D)

def omega {N:ℕ}(U V C D:Color N):ℝ:=reducedTheta U V C D-reducedTheta C D U V
theorem omega_actual {N:ℕ}(U V C D:Color N):
 omega U V C D=2*(pair U D-pair C V):=by
 unfold omega reducedTheta
 rw [pair_symm V C,pair_symm D U]
 ring
theorem actual_dtheta {N:ℕ}(A B U V C D:Color N):
 deriv (fun t:ℝ=>reducedTheta (A+(t:ℂ) • U) (B+(t:ℂ) • V) C D) 0-
 deriv (fun t:ℝ=>reducedTheta (A+(t:ℂ) • C) (B+(t:ℂ) • D) U V) 0=
 2*(pair U D-pair C V):=by
 rw [(theta_actual_deriv A B U V C D).deriv,(theta_actual_deriv A B C D U V).deriv,←omega,omega_actual]

/-- Actual infinitesimal gauge directions are null on the
linearized constrained tangent form (no smooth quotient at
coincident eigenvalues is being presumed). -/
theorem gauge_null {N:ℕ}(A B K:Color N){U V:Color N}(ha:U.IsHermitian)(hb:V.IsHermitian)
 (h:bracket U B+bracket A V=0):omega (bracket K A) (bracket K B) U V=0:=by
 rw [omega_actual,pair_symm (bracket K A),trace_comm_pair hb,trace_comm_pair ha]
 have E:bracket B U= -(bracket U B):=by unfold bracket;abel
 rw [E,neg_mul,Matrix.trace_neg,Complex.neg_re,sub_neg_eq_add,←Complex.add_re,←Matrix.trace_add,←add_mul,add_comm (bracket A V),h,zero_mul,Matrix.trace_zero,Complex.zero_re,mul_zero]
#print axioms plane_bps
#print axioms theta_actual_deriv
#print axioms actual_dtheta
#print axioms gauge_null
end AdS5CFT4.SUSY.CylinderBPS
