import AdS5CFT4.Localization.AnnularHermiteMoments
/-! # Actual two-trace connected polynomial moment on the Weyl ensemble
We retain both ordered distinct marks and same-eigenvalue diagonal.
No independence of eigenvalues is assumed. The proved Hermite direct
minus exchange marginal gives the finite occupied projection identity,
with no factor of N from normalized traces hidden in the definition. -/
noncomputable section
open MeasureTheory Finset Real
namespace AdS5CFT4.Localization.Annular
open JointHermite HermiteKernel

def tracePower(N p:ℕ)(x:cartan N):ℝ:=∑i:Fin N,(scale N*x i)^p

def mean(n p:ℕ):ℝ:=(∫x,tracePower (n+2) p x ∂weylMeasure (n+2))/partition (n+2)

def connected(n p q:ℕ):ℝ:=
    (∫x,tracePower (n+2) p x*tracePower (n+2) q x ∂weylMeasure (n+2))/partition (n+2)-
      mean n p*mean n q

theorem coordinate_int(n p:ℕ)(i:Fin (n+2)):
    Integrable (fun x:cartan (n+2)↦(scale (n+2)*x i)^p) (weylMeasure (n+2)):=by
  simpa using marked_integrable n _ (monomial_admissible (n+2) p 0 (scale (n+2)) 0) i 0

theorem trace_integrable(n p:ℕ):Integrable (tracePower (n+2) p) (weylMeasure (n+2)):=
  integrable_finsetSum _ (fun i _↦coordinate_int n p i)

theorem mean_scaled(n p:ℕ):mean n p=(n+2:ℝ)*scaledMoment (n+2) p:=by
  unfold mean tracePower scaledMoment
  rw [integral_finsetSum _ (fun i _↦coordinate_int n p i)]
  simp only [scale,inv_mul_eq_div]
  have P:(partition (n+2))≠0:=(partition_pos _).ne'
  push_cast
  field_simp [P]

theorem diag_integral_entry(N p:ℕ):
    (∫x:ℝ,(scale N*x)^p*kernel N x x ∂stdGaussian)=∑i:Fin N,entry N p i i:=by
  simp_rw [kernel_gram,mul_sum,←mul_assoc]
  rw [integral_finsetSum (univ:Finset (Fin N)) (fun i _↦entry_integrable N p i i)]
  rfl

theorem measured_mean(n p:ℕ):mean n p=∑i:Fin (n+2),entry (n+2) p i i:=by
  rw [mean_scaled,←diagMoment_exact,diagMoment,diag_integral_entry]
  push_cast
  field_simp

def mixedTest(N p q:ℕ)(z:ℝ×ℝ):ℝ:=(scale N*z.1)^p*(scale N*z.2)^q

theorem exchange_integral_entry(N p q:ℕ):
    (∫z:ℝ×ℝ,mixedTest N p q z*exchangeKernel N z ∂JointHermite.plane)=
    ∑i:Fin N,∑j:Fin N,entry N p i j*entry N q j i:=by
  have E(z:ℝ×ℝ):mixedTest N p q z*exchangeKernel N z=
      ∑i:Fin N,∑j:Fin N,((scale N*z.1)^p*JointHermite.orbital i z.1*JointHermite.orbital j z.1)*
        ((scale N*z.2)^q*JointHermite.orbital j z.2*JointHermite.orbital i z.2):=by
    unfold mixedTest exchangeKernel
    rw [kernel_gram,pow_two,sum_mul,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  simp_rw [E]
  rw [integral_finsetSum (univ:Finset (Fin N)) (fun i _↦integrable_finsetSum (univ:Finset (Fin N)) (fun j _↦
    (entry_integrable N p i j).mul_prod (entry_integrable N q j i)))]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum (univ:Finset (Fin N)) (fun j _↦(entry_integrable N p i j).mul_prod (entry_integrable N q j i))]
  apply sum_congr rfl
  intro j _
  exact integral_prod_mul (μ:=stdGaussian) (ν:=stdGaussian)
    (fun x:ℝ↦(scale N*x)^p*JointHermite.orbital i x*JointHermite.orbital j x)
    (fun y:ℝ↦(scale N*y)^q*JointHermite.orbital j y*JointHermite.orbital i y)

theorem trace_product_split(n p q:ℕ)(x:cartan (n+2)):
    tracePower (n+2) p x*tracePower (n+2) q x=
      tracePower (n+2) (p+q) x+
        ∑j:Fin (n+2),∑l:Fin (n+1),mixedTest (n+2) p q (x j,x (j.succAbove l)):=by
  unfold tracePower mixedTest
  rw [sum_mul]
  simp_rw [mul_sum]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Fin.sum_univ_succAbove _ i,pow_add]

theorem actual_mixed_trace(n p q:ℕ):
    (∫x,tracePower (n+2) p x*tracePower (n+2) q x ∂weylMeasure (n+2))/partition (n+2)=
      mean n (p+q)+observed n (mixedTest (n+2) p q):=by
  simp_rw [trace_product_split]
  have H:∀(i:Fin (n+2))(j:Fin (n+1)),Integrable (fun x:cartan (n+2)↦mixedTest (n+2) p q (x i,x (i.succAbove j))) (weylMeasure (n+2)):=
    fun i j↦marked_integrable n _ (monomial_admissible _ p q (scale (n+2)) (scale (n+2))) i j
  have K:=integrable_finsetSum (univ:Finset (Fin (n+2))) (fun i _↦integrable_finsetSum (univ:Finset (Fin (n+1))) (fun j _↦H i j))
  rw [integral_add (trace_integrable n (p+q)) K,add_div]
  rfl

theorem measured_connected(n p q:ℕ):
    connected n p q=
      (∑i:Fin (n+2),entry (n+2) (p+q) i i)-
        ∑i:Fin (n+2),∑j:Fin (n+2),entry (n+2) p i j*entry (n+2) q j i:=by
  rw [connected,actual_mixed_trace,measured_mean n (p+q)]
  let N:=n+2
  let f:=mixedTest N p q
  have F:jointAdmissible N f:=monomial_admissible N p q (scale N) (scale N)
  change _+observed n f-mean n p*mean n q=_
  rw [actual_joint_observed n f F]
  have E(z:ℝ×ℝ):f z*pairKernel N z.1 z.2=f z*directKernel N z-f z*exchangeKernel N z:=by
    unfold pairKernel directKernel exchangeKernel
    ring
  change _+(∫z:ℝ×ℝ,f z*pairKernel N z.1 z.2 ∂JointHermite.plane)-mean n p*mean n q=_
  simp_rw [E]
  rw [integral_sub (direct_integrable N f F) (exchange_integrable N f F)]
  have J:(∫z:ℝ×ℝ,f z*directKernel N z ∂JointHermite.plane)=mean n p*mean n q:=by
    change (∫z:ℝ×ℝ,(scale N*z.1)^p*(scale N*z.2)^q*directKernel N z ∂JointHermite.plane)=_
    rw [direct_power,diag_integral_entry,diag_integral_entry,measured_mean,measured_mean]
  rw [J,show (∫z:ℝ×ℝ,f z*exchangeKernel N z ∂JointHermite.plane)=_ from exchange_integral_entry N p q]
  ring

#print axioms measured_mean
#print axioms measured_connected
end AdS5CFT4.Localization.Annular
