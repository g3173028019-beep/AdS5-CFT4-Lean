import AdS5CFT4.SUSY.ClassicalWeylScalar
/-! Original finite-colour bosonic classical Weyl action rows,
including actual scalar curvature improvement and nonabelian
potential and matter current. The total derivative is the
genuine original continuum Chart derivative, not symbolic
integration by parts. No quantum anomaly cancellation claimed. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalWeyl
open AdS5CFT4.Gauge
variable {N:ℕ}
lemma pair_subL(X Y Z:C N):pair (X-Y) Z=pair X Z-pair Y Z:=by
 simp [pair,sub_mul,Matrix.trace_sub]
lemma pair_shift(D X:C N)(f:Smooth):
 pair (D-f • X) (D-f • X)=pair D D-2*f*pair X D+f^2*pair X X:=by
 simp only [pair_subL,pair_sub_right,pair_smul_left,pair_smul_right,pair_symm D X]
 ring
lemma d_pair(B:Connection N Smooth)(μ:Space)(X Y:C N):
 continuum.partialD μ (pair X Y)=pair (cov continuum B μ X) Y+pair X (cov continuum B μ Y):=
 trace_product_rule continuum (pack B (fun _=>0)) (.inl μ) X Y
lemma inverse_powers(u:Smooth)(n:ℕ):(a u)^n*(b u)^n=1:=by rw [←mul_pow,ab,one_pow]
/-- One actual scalar kinetic/improvement row after the Weyl
volume and inverse metric factors. Factor two relative to the
usual kinetic action is cleared. -/
theorem actual_scalar_density_row(u:Smooth)(B:Connection N Smooth)(X:C N)(μ:Space):
 (a u)^2*(pair (cov continuum B μ (b u • X)) (cov continuum B μ (b u • X))-
 (continuum.partialD μ (v u μ)+(v u μ)^2)*pair (b u • X) (b u • X))=
 pair (cov continuum B μ X) (cov continuum B μ X)-
 continuum.partialD μ (v u μ*pair X X):=by
 rw [actual_scalar_first]
 simp only [pair_smul_left,pair_smul_right,pair_shift]
 rw [continuum.leibniz,d_pair B,pair_symm (cov continuum B μ X) X]
 calc
 _=(a u*b u)^2*(pair (cov continuum B μ X) (cov continuum B μ X)-
  2*v u μ*pair X (cov continuum B μ X)-continuum.partialD μ (v u μ)*pair X X):=by ring
 _=_:=by rw [ab,one_pow,one_mul];ring
lemma bracket_scale(f g:Smooth)(X Y:C N):bracket (f • X) (g • Y)=(f*g) • bracket X Y:=by
 simp only [bracket,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_sub]
 module
lemma bracket_subR(X Y Z:C N):bracket X (Y-Z)=bracket X Y-bracket X Z:=by
 simp [bracket,Matrix.mul_sub,Matrix.sub_mul]
 abel
lemma bracket_smulR(X Y:C N)(f:Smooth):bracket X (f • Y)=f • bracket X Y:=by
 simp [bracket,Matrix.mul_smul,Matrix.smul_mul,smul_sub]
lemma bracket_smulL(X Y:C N)(f:Smooth):bracket (f • X) Y=f • bracket X Y:=by
 simp [bracket,Matrix.mul_smul,Matrix.smul_mul,smul_sub]
theorem actual_quartic_density_row(u:Smooth)(X Y:C N):
 (a u)^4*pair (bracket (b u • X) (b u • Y)) (bracket (b u • X) (b u • Y))=
 pair (bracket X Y) (bracket X Y):=by
 rw [bracket_scale,pair_smul_left,pair_smul_right]
 calc _=((a u)^4*(b u)^4)*pair (bracket X Y) (bracket X Y):=by ring
      _=_:=by rw [inverse_powers,one_mul]
theorem actual_potential_row(u:Smooth)(X Y:C N):
 bracket (b u • Y) (bracket (b u • Y) (b u • X))=
 (b u)^3 • bracket Y (bracket Y X):=by
 rw [bracket_scale,bracket_scale]
 simp only [pow_succ] <;> congr 1 <;> ring
/-- The actual conformally rescaled scalar color current in
the Yang-Mills Euler density equals the original current.
The term from the nonconstant factor vanishes by [X,X]=0. -/
theorem actual_matter_current(u:Smooth)(B:Connection N Smooth)(X:C N)(μ:Space):
 (a u)^2 • bracket (b u • X) (cov continuum B μ (b u • X))=
 bracket X (cov continuum B μ X):=by
 rw [actual_scalar_first,bracket_scale,bracket_subR,bracket_smulR]
 have H:bracket X X=0:=by simp [bracket]
 rw [H,smul_zero,sub_zero,smul_smul]
 have E:(a u)^2*(b u*b u)=1:=by
  rw [←pow_two,inverse_powers]
 rw [E,one_smul]
#print axioms actual_scalar_density_row
#print axioms actual_quartic_density_row
#print axioms actual_potential_row
#print axioms actual_matter_current
end AdS5CFT4.SUSY.ClassicalWeyl
