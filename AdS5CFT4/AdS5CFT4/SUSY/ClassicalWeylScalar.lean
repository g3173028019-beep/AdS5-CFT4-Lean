import AdS5CFT4.Moduli.CoulombLandauSmooth
/-! Actual nonconstant smooth Weyl rescaling of the adjoint
scalar in the interacting four-coordinate SYM connection.
Reuse the true smooth spacetime chart and its independently
verified exponential derivative. No assumption of homogeneous
time-dependence. Curvature/metric read is supplied separately. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalWeyl
open AdS5CFT4.Gauge AdS5CFT4.Moduli.LandauW
variable {N:ℕ}
abbrev C (N:ℕ):=Colour N Smooth
def a(u:Smooth):Smooth:=expS u
def b(u:Smooth):Smooth:=expS (-u)
def v(u:Smooth)(μ:Space):Smooth:=continuum.partialD μ u
theorem ab(u:Smooth):a u*b u=1:=by
 ext x
 change Complex.exp (u.val x)*Complex.exp (-u.val x)=1
 rw [←Complex.exp_add,add_neg_cancel,Complex.exp_zero]
lemma ba(u:Smooth):b u*a u=1:=by rw [mul_comm,ab]
lemma da(u:Smooth)(μ:Space):continuum.partialD μ (a u)=a u*v u μ:=actual_exp_deriv μ u
lemma db(u:Smooth)(μ:Space):continuum.partialD μ (b u)=-(b u*v u μ):=by
 unfold b v
 rw [actual_exp_deriv,map_neg]
 ring
lemma cov_add(B:Connection N Smooth)(μ:Space)(X Y:C N):
 cov continuum B μ (X+Y)=cov continuum B μ X+cov continuum B μ Y:=by
 simp only [cov,bracket,map_add,mul_add,add_mul]
 abel
lemma cov_sub(B:Connection N Smooth)(μ:Space)(X Y:C N):
 cov continuum B μ (X-Y)=cov continuum B μ X-cov continuum B μ Y:=by
 simp only [cov,bracket,map_sub,mul_sub,sub_mul]
 abel
theorem cov_product(B:Connection N Smooth)(μ:Space)(f:Smooth)(X:C N):
 cov continuum B μ (f • X)=continuum.partialD μ f • X+f • cov continuum B μ X:=by
 have E:entryD continuum μ (f • X)=continuum.partialD μ f • X+f • entryD continuum μ X:=by
  apply Matrix.ext
  intro i j
  exact continuum.leibniz μ f (X i j)
 simp only [cov,bracket,E,Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_sub]
 abel
/-- Actual first derivative of the transformed original field
Y'=exp(-u)Y, gauge connection as a one-form unchanged. -/
theorem actual_scalar_first(u:Smooth)(B:Connection N Smooth)(X:C N)(μ:Space):
 cov continuum B μ (b u • X)=b u • (cov continuum B μ X-v u μ • X):=by
 rw [cov_product,db]
 simp only [smul_sub,smul_smul]
 module
theorem actual_scalar_second_combo(u:Smooth)(B:Connection N Smooth)(X:C N)(μ:Space):
 cov continuum B μ (cov continuum B μ (b u • X))+
 (2*v u μ) • cov continuum B μ (b u • X)+
 (continuum.partialD μ (v u μ)+(v u μ)^2) • (b u • X)=
 b u • cov continuum B μ (cov continuum B μ X):=by
 rw [actual_scalar_first, cov_product,db,cov_sub,cov_product]
 simp only [smul_add,smul_sub,neg_smul,smul_smul]
 module
def w:Space→Smooth:=lorentzWeight
def d2(B:Connection N Smooth)(X:C N):C N:=
 ∑μ:Space,w μ • cov continuum B μ (cov continuum B μ X)
def vGrad(u:Smooth)(B:Connection N Smooth)(X:C N):C N:=
 ∑μ:Space,(w μ*v u μ) • cov continuum B μ X
def boxU(u:Smooth):Smooth:=∑μ:Space,w μ*continuum.partialD μ (v u μ)
def qU(u:Smooth):Smooth:=∑μ:Space,w μ*(v u μ)^2
/-- The actual conformal metric scalar wave has the b²
factor, the 2v·D first derivative, and the negative R/6
contribution +b²(box u+v²); combine original matrix rows. -/
def conformalKG(u:Smooth)(B:Connection N Smooth)(X:C N):C N:=
 (b u)^2 • (d2 B X+(2:Smooth) • vGrad u B X+(boxU u+qU u) • X)
theorem actual_KG_covariant(u:Smooth)(B:Connection N Smooth)(X:C N):
 conformalKG u B (b u • X)=(b u)^3 • d2 B X:=by
 have S:(d2 B (b u • X)+(2:Smooth) • vGrad u B (b u • X)+(boxU u+qU u) • (b u • X))=
   b u • d2 B X:=by
  unfold d2 vGrad boxU qU
  rw [add_smul]
  simp only [Finset.smul_sum,Finset.sum_smul,←Finset.sum_add_distrib]
  simp only [smul_smul]
  apply Finset.sum_congr rfl
  intro μ _
  have H:=congrArg (fun Z:C N=>w μ • Z) (actual_scalar_second_combo u B X μ)
  simp only [smul_add,smul_smul] at H
  convert H using 1 <;> module
 unfold conformalKG
 rw [S,smul_smul] <;> congr 1 <;> ring
#print axioms ab
#print axioms actual_scalar_first
#print axioms actual_scalar_second_combo
#print axioms actual_KG_covariant
end AdS5CFT4.SUSY.ClassicalWeyl
