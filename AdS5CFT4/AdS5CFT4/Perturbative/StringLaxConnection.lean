import AdS5CFT4.Perturbative.StringLaxEquation
/-! # Reconstructed complex spectral-parameter flatness from original currents. -/
noncomputable section
namespace AdS5CFT4.Perturbative.StringLax
open AdS5CFT4.Moduli.IIB Matrix Complex
open scoped BigOperators Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
variable {n:ℕ}
def cx (A:RM n):CM n:=A.map Complex.ofRealHom
theorem cx_add (A B:RM n):cx (A+B)=cx A+cx B:=by ext i j;simp [cx]
theorem cx_sub (A B:RM n):cx (A-B)=cx A-cx B:=by ext i j;simp [cx]
theorem cx_zero:cx (0:RM n)=0:=by ext i j;simp [cx]
theorem cx_br (A B:RM n):cx (br A B)=cx A*cx B-cx B*cx A:=by simp [br,cx,Matrix.map_sub,Matrix.map_mul]
def mixL (z:ℂ) (A B:CM n):CM n:=(1-z^2)⁻¹ • (A+z • B)
def Ltime (S:V n) (k:ℝ) (X:Sheet n) (z:ℂ):Fld (CM n):=fun t s=>mixL z (cx (Jt S k X t s)) (cx (Js S k X t s))
def Lspace (S:V n) (k:ℝ) (X:Sheet n) (z:ℂ):Fld (CM n):=fun t s=>mixL z (cx (Js S k X t s)) (cx (Jt S k X t s))
def dTs (S:V n) (k:ℝ) (X:Sheet n) (z:ℂ):Fld (CM n):=fun t s=>
  mixL z (cx (differential S k (X.x t s) (X.u t s) (X.v t s) (X.mix t s)))
    (cx (differential S k (X.x t s) (X.v t s) (X.v t s) (X.ss t s)))
def dSt (S:V n) (k:ℝ) (X:Sheet n) (z:ℂ):Fld (CM n):=fun t s=>
  mixL z (cx (differential S k (X.x t s) (X.v t s) (X.u t s) (X.mix t s)))
    (cx (differential S k (X.x t s) (X.u t s) (X.u t s) (X.tt t s)))
theorem complex_der {f:ℝ→RM n} {v:RM n} {t:ℝ} (H:HasDerivAt f v t):
    HasDerivAt (fun t=>cx (f t)) (cx v) t:=by
  apply hasDerivAt_pi.mpr;intro i;apply hasDerivAt_pi.mpr;intro j
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp (hasDerivAt_pi.mp H i) j)
theorem ldiff (z:ℂ) {f g:ℝ→CM n} {a b:CM n} {t:ℝ}
    (F:HasDerivAt f a t) (G:HasDerivAt g b t):
    HasDerivAt (fun x=>mixL z (f x) (g x)) (mixL z a b) t:=by
  exact (F.add (G.const_smul z)).const_smul (1-z^2)⁻¹
theorem partials (S:V n) (k:ℝ) (X:Sheet n) (z:ℂ) (t s:ℝ):
    HasDerivAt (fun t=>Lspace S k X z t s) (dSt S k X z t s) t ∧
    HasDerivAt (Ltime S k X z t) (dTs S k X z t s) s:=by
  exact ⟨ldiff z (complex_der (current_diff S k (X.dt t s) (X.dsv t s))) (complex_der (current_diff S k (X.dt t s) (X.dtt t s))),
    ldiff z (complex_der (current_diff S k (X.ds t s) (X.dtu t s))) (complex_der (current_diff S k (X.ds t s) (X.dss t s)))⟩
theorem flat_algebra {z:ℂ} (Z:1-z^2≠0) (A B Bt As At Bs:CM n)
    (M:Bt-As+(A*B-B*A)=0) (E:At-Bs=0):
    mixL z Bt At-mixL z As Bs+
      (mixL z A B*mixL z B A-mixL z B A*mixL z A B)=0:=by
  have C:Bt-As= -(A*B-B*A):=eq_neg_of_add_eq_zero_left M
  have P:mixL z Bt At-mixL z As Bs= -((1-z^2)⁻¹ • (A*B-B*A)):=by
    unfold mixL;rw [←smul_sub,add_sub_add_comm,←smul_sub,E,C,smul_zero,add_zero,smul_neg]
  have Q:mixL z A B*mixL z B A-mixL z B A*mixL z A B=(1-z^2)⁻¹ • (A*B-B*A):=by
    unfold mixL
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul,←smul_sub]
    have J:(A+z • B)*(B+z • A)-(B+z • A)*(A+z • B)=(1-z^2) • (A*B-B*A):=by
      simp only [Matrix.add_mul,Matrix.mul_add,mul_smul_comm,smul_mul_assoc,smul_smul,sub_smul,smul_sub,one_smul,pow_two];module
    rw [J,smul_smul,show (1-z^2)⁻¹*(1-z^2)⁻¹*(1-z^2)=(1-z^2)⁻¹ by field_simp]
  rw [P,Q,neg_add_cancel]
theorem actual_flat (S:V n) {k:ℝ} (K:k≠0) (X:Sheet n) (O:onQuadric S k X)
    (NH:∀i,S i≠0) (E:EL S X) {z:ℂ} (Z:1-z^2≠0) (t s:ℝ):
    dSt S k X z t s-dTs S k X z t s+
      (Ltime S k X z t s*Lspace S k X z t s-Lspace S k X z t s*Ltime S k X z t s)=0:=by
  have M:=congrArg cx (maurer_identity S K X O t s)
  have H:=congrArg cx (conservation S K X O NH E t s)
  simp only [cx_add,cx_sub,cx_zero,cx_br] at M H
  exact flat_algebra Z _ _ _ _ _ _ M H
end AdS5CFT4.Perturbative.StringLax
#print axioms AdS5CFT4.Perturbative.StringLax.actual_flat
