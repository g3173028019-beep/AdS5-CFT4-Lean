import AdS5CFT4.Perturbative.SpinEulerLagrange
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Independent coherent-spin Landau–Lifshitz fluctuation

The prior *gauge-side* Berry and exchange-energy variation gives
∂ₛn=−(1/(8π²)) n×∂ₓ²n, for x∈[0,1] and slow global time s=λt/J².
Thus with angular coordinate σ=2πx it is ∂ₛn=−n×nσσ/2.
Compute its actual rotating polarization linearization. k=−2m is the
Bloch winding of the two-plane spinor with opposite angular phases. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CircularFluct.LL
open Real Complex Matrix LongWave
open scoped Matrix
set_option linter.unusedSimpArgs false

/-- No rescaling of the physical one-loop coefficient is presumed: the
previous Berry–Dirichlet variation is invoked at k=1/(32π²), and the
angular σ=2πx conversion is done on the true second derivative vector. -/
theorem angular_LL (u y:Spinor) (q:SpinVector) (hu:mag u=1) (hy:(sip u y).re=0) :
    (∀ w:Spinor,(sip u w).re=0→dp (dbloch u w)
      (force (1/(32*Real.pi^2)) (bloch u) (dbloch u y) (fun j=>(2*Real.pi)^2*q j))=0) ↔
      (∀ j,dbloch u y j= -(bloch u ⨯₃ q) j/2) := by
  rw [strong_equation _ u y _ hu hy]
  have E (j:Fin 3) : (bloch u ⨯₃ (fun j=>(2*Real.pi)^2*q j)) j =
      (2*Real.pi)^2*(bloch u ⨯₃ q) j := by
    fin_cases j <;> simp [cross_apply] <;> ring
  simp_rw [E]
  have K (x:ℝ) : -(4*(1/(32*Real.pi^2)))*((2*Real.pi)^2*x)= -x/2 := by
    field_simp [Real.pi_ne_zero];ring
  simp_rw [K]

def U (k x : ℝ) : SpinVector := ![Real.cos (k*x),Real.sin (k*x),0]
def V (k x : ℝ) : SpinVector := ![-Real.sin (k*x),Real.cos (k*x),0]
def W : SpinVector := ![0,0,1]

def circularSpinor (m σ : ℝ) : Spinor := fun b=>
  Complex.mk (CircularString.rad*Real.cos (if b then -(m*σ) else m*σ))
    (CircularString.rad*Real.sin (if b then -(m*σ) else m*σ))

theorem true_Bloch (m σ:ℝ) : mag (circularSpinor m σ)=1 ∧ bloch (circularSpinor m σ)=U (-2*m) σ := by
  have R:=CircularString.rad_sq
  have S:=Real.sin_sq_add_cos_sq (m*σ)
  have X:(-2:ℝ)*m*σ= -(2*(m*σ)):=by ring
  constructor
  · simp [mag,circularSpinor,Complex.normSq_apply]
    linear_combination 2*CircularString.rad^2*S+2*R
  · funext i
    fin_cases i
    · simp [bloch,circularSpinor,U,X,Real.cos_two_mul',Complex.mul_re,Complex.mul_im]
      rw [show (2:ℝ)*m*σ=2*(m*σ) by ring,Real.cos_two_mul']
      linear_combination 2*(Real.cos (m*σ)^2-Real.sin (m*σ)^2)*R
    · simp [bloch,circularSpinor,U,X,Real.sin_two_mul,Complex.mul_re,Complex.mul_im]
      rw [show (2:ℝ)*m*σ=2*(m*σ) by ring,Real.sin_two_mul]
      linear_combination -4*Real.sin (m*σ)*Real.cos (m*σ)*R
    · simp [bloch,circularSpinor,U,Complex.normSq_apply]

theorem U_deriv (k x : ℝ) (i : Fin 3) :
    HasDerivAt (fun s=>U k s i) (k*V k x i) x := by
  have D : HasDerivAt (fun s:ℝ=>k*s) k x := by simpa using (hasDerivAt_id x).const_mul k
  fin_cases i
  · simpa [U,V,mul_comm] using D.cos
  · simpa [U,V,mul_comm] using D.sin
  · simpa [U,V] using hasDerivAt_const x (0:ℝ)

theorem V_deriv (k x : ℝ) (i : Fin 3) :
    HasDerivAt (fun s=>V k s i) (-k*U k x i) x := by
  have D : HasDerivAt (fun s:ℝ=>k*s) k x := by simpa using (hasDerivAt_id x).const_mul k
  fin_cases i
  · convert D.sin.neg using 1
    · rfl
    · simp [U,V,mul_comm]
  · simpa [U,V,mul_comm] using D.cos
  · simpa [U,V] using hasDerivAt_const x (0:ℝ)

theorem U_second (k x:ℝ) (i:Fin 3) :
    deriv (fun s=>deriv (fun y=>U k y i) s) x = -k^2*U k x i := by
  simp_rw [(U_deriv k _ i).deriv]
  rw [((V_deriv k x i).const_mul k).deriv]
  ring

def deviation (k x a b:ℝ) : SpinVector := fun i=>a*V k x i+b*W i
def spatialSecond (k x a a' a'' b'' : ℝ) : SpinVector :=
  fun i=>(a''-k^2*a)*V k x i-2*k*a'*U k x i+b''*W i

/-- The stated second derivative is that of actual spatial functions in
the true rotating frame, including the longitudinal frame derivative. -/
theorem actual_second (k x:ℝ) (a b da db:ℝ→ℝ) (a2 b2:ℝ)
    (A:∀s,HasDerivAt a (da s) s) (B:∀s,HasDerivAt b (db s) s)
    (A2:HasDerivAt da a2 x) (B2:HasDerivAt db b2 x) (i:Fin 3) :
    deriv (fun s=>deriv (fun y=>deviation k y (a y) (b y) i) s) x =
      spatialSecond k x (a x) (da x) a2 b2 i := by
  have H (s:ℝ) :
      deriv (fun y=>deviation k y (a y) (b y) i) s =
        da s * V k s i + a s * (-k*U k s i) + db s*W i := by
    exact (((A s).mul (V_deriv k s i)).add ((B s).mul_const (W i))).deriv
  simp_rw [H]
  have E:=(((A2.mul (V_deriv k x i)).add ((A x).mul ((U_deriv k x i).const_mul (-k)))).add
    (B2.mul_const (W i))).deriv
  convert E using 1
  unfold spatialSecond
  ring

theorem tangent (k x a b:ℝ) : dp (U k x) (deviation k x a b)=0 := by
  simp [dp,deviation,U,V,W,Fin.sum_univ_three]
  ring

/-- Actual linearization of the cross product in the time-evolution law. -/
theorem linear_cross (k x a b a' a'' b'' :ℝ) (i:Fin 3) :
    ((deviation k x a b) ⨯₃ (fun j=> -k^2*U k x j)) i +
      (U k x ⨯₃ spatialSecond k x a a' a'' b'') i =
      a''*W i-(b''+k^2*b)*V k x i := by
  fin_cases i <;> simp [cross_apply,deviation,spatialSecond,U,V,W]
  · ring
  · ring
  · linear_combination a''*Real.sin_sq_add_cos_sq (k*x)

theorem actual_LL_linear (k x a b a' a'' b'' at_ bt_ :ℝ) :
    (∀ i,deviation k x at_ bt_ i =
      -(((deviation k x a b) ⨯₃ (fun j=> -k^2*U k x j)) i+
      (U k x ⨯₃ spatialSecond k x a a' a'' b'') i)/2) ↔
      at_=(b''+k^2*b)/2 ∧ bt_= -a''/2 := by
  simp_rw [linear_cross]
  constructor
  · intro H
    have H0:=H 0
    have H1:=H 1
    have H2:=H 2
    simp [deviation,U,V,W] at H0 H1 H2
    refine ⟨?_,by linarith⟩
    have H3 : (at_-(b''+k^2*b)/2)*(Real.sin (k*x)^2+Real.cos (k*x)^2)=0 := by
      linear_combination -Real.sin (k*x)*H0+Real.cos (k*x)*H1
    rw [Real.sin_sq_add_cos_sq,mul_one] at H3
    exact sub_eq_zero.mp H3
  · rintro ⟨A,B⟩ i
    rw [A,B]
    unfold deviation
    ring

/-- Fourier amplitudes of the independently computed two spin fields. -/
def LLfreq (m n:ℝ) := n^2*(n^2-4*m^2)/4
theorem LL_fourier {n f:ℂ} (hn:n≠0) (m:ℂ) :
    (-I*f*(-2*I*f/n^2)=(4*m^2-n^2)/2 ∧
      -I*f=n^2*(-2*I*f/n^2)/2) ↔ f^2=n^2*(n^2-4*m^2)/4 := by
  have H : n^2≠0:=pow_ne_zero _ hn
  have J : -I*f=n^2*(-2*I*f/n^2)/2 := by field_simp [H] <;> ring
  have E : ((-I*f*(-2*I*f/n^2))-(4*m^2-n^2)/2)*(2*n^2) =
      -4*(f^2-n^2*(n^2-4*m^2)/4) := by
    field_simp [H]
    linear_combination 4*f^2*(I_sq)
  constructor
  · rintro ⟨h,_⟩
    rw [h,sub_self,zero_mul] at E
    linear_combination E/4
  · intro h
    refine ⟨?_,J⟩
    rw [h,sub_self,mul_zero] at E
    have nz : (2:ℂ)*n^2≠0:=mul_ne_zero (by norm_num) H
    exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_right nz)

end AdS5CFT4.Perturbative.CircularFluct.LL
#print axioms AdS5CFT4.Perturbative.CircularFluct.LL.true_Bloch
#print axioms AdS5CFT4.Perturbative.CircularFluct.LL.actual_second
#print axioms AdS5CFT4.Perturbative.CircularFluct.LL.actual_LL_linear
#print axioms AdS5CFT4.Perturbative.CircularFluct.LL.LL_fourier
