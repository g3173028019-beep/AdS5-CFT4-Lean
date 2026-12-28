import AdS5CFT4.Perturbative.MomentumTwistorIncidence
import AdS5CFT4.Perturbative.DualGrassmannClosure
/-! # Recovering actual dual line and odd line from adjacent twistors.
Two independent neighbouring spinors allow algebraic recovery of the
true dual coordinate x and the underlying actual dual Grassmann
coordinate θ modulo the Ward constraints. Odd variables remain in an
arbitrary module, in particular the real external odd quotient. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Twistor
open Matrix Finset AdS5CFT4.SUSY AdS5CFT4.Perturbative.Dual
open scoped Matrix
def recover (a b:Z):Mat:=((cols a.2 b.2*(cols a.1 b.1)⁻¹)*eps⁻¹).transpose
theorem recover_line (x:Mat) (u v:Weyl) (A:angle u v≠0):
    recover (line x u) (line x v)=x:=by
  unfold recover line
  simp only [lower_cols]
  rw [mul_nonsing_inv_cancel_right (A:=cols u v) (x.transpose*eps) (isUnit_iff_ne_zero.mpr (by rw [det_cols];exact A)),
    mul_nonsing_inv_cancel_right (A:=eps) x.transpose (by rw [eps_det];exact isUnit_one),transpose_transpose]
theorem actual_recovery {n:ℕ} (p:Polygon n) {i:ℕ} (I:i<n) (A:angle (p.u i) (p.u (i+1))≠0):
    recover (actualZ p i) (actualZ p (i+1))=p.x (i+1):=by
  rw [actual_incidence p I]
  exact recover_line _ _ _ A
section Odd
variable {V:Type*}[AddCommGroup V][Module ℂ V]
def chi (u:Weyl) (X:Fin 2→V):V:=u 0•X 1-u 1•X 0
theorem chi_shear (u:Weyl) (X Y:Fin 2→V) (η:V) (H:∀α,X α-Y α=u α•η):
    chi u X=chi u Y:=by
  apply sub_eq_zero.mp
  calc
    chi u X-chi u Y=u 0•(X 1-Y 1)-u 1•(X 0-Y 0):=by simp [chi,smul_sub];abel
    _=0:=by rw [H,H,smul_smul,smul_smul,mul_comm (u 0) (u 1),sub_self]
def recoverOdd (u v:Weyl) (a b:V):Fin 2→V:=
  ![(angle u v)⁻¹•(v 0•a-u 0•b),(angle u v)⁻¹•(v 1•a-u 1•b)]
theorem recover_odd_line (u v:Weyl) (X:Fin 2→V) (A:angle u v≠0):
    recoverOdd u v (chi u X) (chi v X)=X:=by
  have E₀:v 0•chi u X-u 0•chi v X=angle u v•X 0:=by simp [chi,angle,smul_sub,sub_smul,smul_smul];module
  have E₁:v 1•chi u X-u 1•chi v X=angle u v•X 1:=by simp [chi,angle,smul_sub,sub_smul,smul_smul];module
  funext i
  fin_cases i
  · change (angle u v)⁻¹•(v 0•chi u X-u 0•chi v X)=X 0
    rw [E₀,smul_smul,inv_mul_cancel₀ A,one_smul]
  · change (angle u v)⁻¹•(v 1•chi u X-u 1•chi v X)=X 1
    rw [E₁,smul_smul,inv_mul_cancel₀ A,one_smul]
end Odd
def actualChi {n:ℕ} (N:0<n) (u:Fin n→Weyl) (base:Fin 2→Fin 4→QLeg u) (i:ℕ) (a:Fin 4):QLeg u:=
  chi (extend N u i) (fun α=>theta N u base i α a)
theorem actual_odd_incidence {n:ℕ} (N:0<n) (u:Fin n→Weyl) (base:Fin 2→Fin 4→QLeg u) (i:ℕ) (a:Fin 4):
    actualChi N u base i a=chi (extend N u i) (fun α=>theta N u base (i+1) α a):=
  chi_shear _ _ _ (extendEta N u i a) (fun α=>theta_edge N u base i α a)
theorem actual_odd_recover {n:ℕ} (N:0<n) (u:Fin n→Weyl) (base:Fin 2→Fin 4→QLeg u) (i:ℕ) (a:Fin 4)
    (A:angle (extend N u i) (extend N u (i+1))≠0):
    recoverOdd (extend N u i) (extend N u (i+1)) (actualChi N u base i a) (actualChi N u base (i+1) a)=
      fun α=>theta N u base (i+1) α a:=by
  rw [actual_odd_incidence N u base i a]
  exact recover_odd_line _ _ _ A
theorem actualChi_closed {n:ℕ} (N:0<n) (u:Fin n→Weyl) (base:Fin 2→Fin 4→QLeg u) (a:Fin 4):
    actualChi N u base n a=actualChi N u base 0 a:=by
  unfold actualChi
  rw [extend_close,theta_closed]
end AdS5CFT4.Perturbative.Twistor
#print axioms AdS5CFT4.Perturbative.Twistor.actual_recovery
#print axioms AdS5CFT4.Perturbative.Twistor.actual_odd_recover
