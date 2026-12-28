import AdS5CFT4.Protected.RCurrentNormalization
/-! # The diagonal, equal-plane Cartan is not a single SO(2) generator
The same tr₄ T²=1 convention in which the vacuum two-point function
calibrated a single rotation is imposed on the diagonal rotation. Three
complex scalars have the same charge; its four chiral-spinor charges
are then forced by the real six in Λ²4 and tracelessness. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticLandau
open AdS5CFT4.SUSY.Scalar Real Matrix
open scoped Matrix
def spinCharge (q:ℝ):Fin 4→ℝ:= ![3*q/2,-q/2,-q/2,-q/2]
def cartan (q:ℝ):FourByFour:=diagonal (fun i=>(spinCharge q i:ℂ))
theorem only_weights (a:Fin 4→ℝ) (q:ℝ) (tr:∑i,a i = 0)
    (s:∀j:Fin 3,a 0+a j.succ=q):a=spinCharge q:=by
  have A:=s 0;have B:=s 1;have C:=s 2
  simp only [Fin.sum_univ_four] at tr
  change a 0+a 1=q at A;change a 0+a 2=q at B;change a 0+a 3=q at C
  funext i;fin_cases i <;> simp [spinCharge] <;>linarith
theorem representation (q:ℝ) (z:Three):
    Complex.I • (cartan q*pack z+pack z*(cartan q).transpose)
    =pack (fun j=>Complex.I*(q:ℂ)*z j):=by
  ext i j
  simp only [cartan,Matrix.diagonal_transpose,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [spinCharge,pack,map_mul] <;>push_cast <;>ring
theorem index (q:ℝ):(∑i,(spinCharge q i)^2)=3*q^2:=by simp [spinCharge,Fin.sum_univ_four];ring
def qScalar:ℝ:=1/sqrt 3
def qUnit:ℝ:=qScalar/2
theorem canonical_q {q:ℝ} (p:0<q):(∑i,(spinCharge q i)^2)=1 ↔ q=qScalar:=by
  have t:0<sqrt (3:ℝ):=by positivity
  have sq:(sqrt (3:ℝ))^2=3:=sq_sqrt (by norm_num)
  have x:3*qScalar^2=1:=by unfold qScalar;rw [div_pow,sq];norm_num
  have qp:0<qScalar:=by unfold qScalar;positivity
  rw [index];constructor
  · intro h;nlinarith [sq_nonneg (q-qScalar)]
  · rintro rfl;exact x
theorem charge_units:spinCharge qScalar= ![3*qUnit,-qUnit,-qUnit,-qUnit]:=by
  funext i;fin_cases i <;>simp [spinCharge,qUnit] <;>ring
#print axioms only_weights
#print axioms representation
#print axioms canonical_q
end AdS5CFT4.Gauge.MagneticLandau
