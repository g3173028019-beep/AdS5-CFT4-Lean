import AdS5CFT4.Localization.AnnularCenterGaussian
import AdS5CFT4.Localization.AnnularPolynomialMeasure
import AdS5CFT4.Localization.MatrixStein
/-! Exact finite-rank binomial convolution of measured trace moments
with the independent real Gaussian center. Both single and double
trace polynomials are actual functions of the same original Cartan.
This is not an independent complex Wick model. -/
open Real Finset MvPolynomial MeasureTheory
noncomputable section
namespace AdS5CFT4.Localization.AnnularCenter
open JointHermite MatrixStein

def Z(N:ℕ):Poly N:=C (scale N)*∑i:Fin N,X i
def uX{N:ℕ}(i:Fin N):Poly N:=C (scale N)*X i
def sX{N:ℕ}(i:Fin N):Poly N:=C (scale N)*(X i-C (1/(N:ℝ))*∑j:Fin N,X j)
def U(N p:ℕ):Poly N:=∑i:Fin N,(uX i)^p
def S(N p:ℕ):Poly N:=∑i:Fin N,(sX i)^p

theorem Z_eval{N:ℕ}(x:cartan N):eval x (Z N)=center x:=by
  simp [Z,scale,center_read]
theorem U_eval{N:ℕ}(p:ℕ)(x:cartan N):eval x (U N p)=Annular.tracePower N p x:=by
  simp [U,uX,Annular.tracePower]
theorem S_eval{N:ℕ}(p:ℕ)(x:cartan N):eval x (S N p)=Annular.tracePower N p (traceFree x):=by
  simp only [S,sX,Annular.tracePower,map_sum,map_pow,map_mul,eval_C,map_sub,eval_X,traceFree]
  apply sum_congr rfl
  intro i _;congr 1;ring

def coefficient(N p h:ℕ):ℝ:=(p.choose h:ℝ)/(N:ℝ)^h

theorem split_X{N:ℕ}(i:Fin N):uX i=C (1/(N:ℝ))*Z N+sX i:=by
  unfold uX sX Z;ring

theorem trace_expand(N p:ℕ):U N p=
    ∑h∈range (p+1),C (coefficient N p h)*(Z N)^h*S N (p-h):=by
  unfold U
  simp_rw [split_X,add_pow]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  unfold S coefficient
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_pow,←map_pow,show (1/(N:ℝ))^h=1/(N:ℝ)^h by rw [div_pow,one_pow],
    show C ((p.choose h:ℝ)/(N:ℝ)^h)=C (p.choose h:ℝ)*C (1/(N:ℝ)^h) by rw [div_eq_mul_inv,one_div,map_mul],
    map_natCast]
  ring

theorem W_center_one{N:ℕ}(H:0<N)(h p:ℕ):
    W (Z N^h*S N p)=moment h*W (S N p):=by
  simp_rw [measured,map_mul,map_pow,Z_eval,S_eval]
  rw [actual_center_factor H (Annular.tracePower N p) (by unfold Annular.tracePower;fun_prop)]
  ring

theorem W_center_pair{N:ℕ}(H:0<N)(h p q:ℕ):
    W (Z N^h*(S N p*S N q))=moment h*W (S N p*S N q):=by
  simp_rw [measured,map_mul,map_pow,Z_eval,S_eval]
  rw [actual_center_factor H (fun x↦Annular.tracePower N p x*Annular.tracePower N q x)
    (by unfold Annular.tracePower;fun_prop)]
  ring

def meanSU(n p:ℕ):ℝ:=W (S (n+2) p)
def productSU(n p q:ℕ):ℝ:=W (S (n+2) p*S (n+2) q)
def covarianceSU(n p q:ℕ):ℝ:=productSU n p q-meanSU n p*meanSU n q

theorem actual_SU_mean(n p:ℕ):meanSU n p=
    (∫x,Annular.tracePower (n+2) p (traceFree x) ∂weylMeasure (n+2))/partition (n+2):=by
  simp [meanSU,measured,S_eval]
theorem actual_SU_product(n p q:ℕ):productSU n p q=
    (∫x,Annular.tracePower (n+2) p (traceFree x)*Annular.tracePower (n+2) q (traceFree x) ∂weylMeasure (n+2))/partition (n+2):=by
  simp [productSU,measured,map_mul,S_eval]

theorem U_mean(n p:ℕ):W (U (n+2) p)=Annular.mean n p:=by
  simp [measured,U_eval,Annular.mean]
theorem U_product(n p q:ℕ):W (U (n+2) p*U (n+2) q)=
    (∫x,Annular.tracePower (n+2) p x*Annular.tracePower (n+2) q x ∂weylMeasure (n+2))/partition (n+2):=by
  simp [measured,map_mul,U_eval]

theorem mean_expand(n p:ℕ):Annular.mean n p=
    ∑h∈range (p+1),coefficient (n+2) p h*moment h*meanSU n (p-h):=by
  rw [←U_mean,trace_expand,W_sum]
  apply sum_congr rfl
  intro h _
  rw [mul_assoc,W_Cmul,W_center_one (by omega),meanSU]
  ring

theorem product_expand(n p q:ℕ):W (U (n+2) p*U (n+2) q)=
    ∑h∈range (p+1),∑k∈range (q+1),coefficient (n+2) p h*coefficient (n+2) q k*
      moment (h+k)*productSU n (p-h) (q-k):=by
  rw [trace_expand (n+2) p,trace_expand (n+2) q,sum_mul]
  simp_rw [mul_sum,W_sum]
  apply sum_congr rfl
  intro h _
  apply sum_congr rfl
  intro k _
  have E:(C (coefficient (n+2) p h)*Z (n+2)^h*S (n+2) (p-h))*
      (C (coefficient (n+2) q k)*Z (n+2)^k*S (n+2) (q-k))=
      C (coefficient (n+2) p h*coefficient (n+2) q k)*
       (Z (n+2)^(h+k)*(S (n+2) (p-h)*S (n+2) (q-k))):=by
    rw [map_mul,pow_add];ring
  rw [E,W_Cmul,W_center_pair (by omega)]
  unfold productSU;ring

theorem covariance_expand(n p q:ℕ):Annular.connected n p q=
    ∑h∈range (p+1),∑k∈range (q+1),
      coefficient (n+2) p h*coefficient (n+2) q k*
      (moment (h+k)*covarianceSU n (p-h) (q-k)+
        (moment (h+k)-moment h*moment k)*meanSU n (p-h)*meanSU n (q-k)):=by
  unfold Annular.connected
  rw [←U_product,product_expand,mean_expand n p,mean_expand n q,sum_mul]
  simp_rw [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro h _
  apply sum_congr rfl
  intro k _
  unfold covarianceSU;ring

@[simp] theorem coefficient_zero(N p:ℕ):coefficient N p 0=1:=by simp [coefficient]
@[simp] theorem SU_linear_zero(n:ℕ):meanSU n 1=0:=by
  rw [actual_SU_mean]
  have E(x:cartan (n+2)):Annular.tracePower (n+2) 1 (traceFree x)=0:=by
    simp only [Annular.tracePower,pow_one,←mul_sum,traceFree_sum (by omega : 0<n+2),mul_zero]
  simp [E]
theorem SU_linear_cov_zero(n p:ℕ):covarianceSU n p 1=0:=by
  have E(x:cartan (n+2)):Annular.tracePower (n+2) 1 (traceFree x)=0:=by
    simp only [Annular.tracePower,pow_one,←mul_sum,traceFree_sum (by omega : 0<n+2),mul_zero]
  simp [covarianceSU,actual_SU_product,E]

#print axioms trace_expand
#print axioms covariance_expand
#print axioms SU_linear_cov_zero
end AdS5CFT4.Localization.AnnularCenter
