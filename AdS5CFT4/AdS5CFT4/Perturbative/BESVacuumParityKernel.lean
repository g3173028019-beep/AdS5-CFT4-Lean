import AdS5CFT4.Perturbative.BESCuspFiniteGSolutionContinuity
import AdS5CFT4.Perturbative.BESCuspEvenSource

/-! Actual parity of the physical finite-g BES vacuum integral kernel.
These are the two parity functions required by the GKP excitation
dispersion, not new chosen solutions or perturbative approximations. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set
open scoped BoundedContinuousFunction Interval
set_option backward.isDefEq.respectTransparency false

theorem bessel0_neg_actual(x:ℝ):bessel0 (-x)=bessel0 x:=by
  unfold bessel0
  simp only [mul_neg,neg_mul,cos_neg]

theorem bessel1_neg_actual(x:ℝ):bessel1 (-x)= -bessel1 x:=by
  unfold bessel1
  simp only [mul_neg,neg_mul,sin_neg,intervalIntegral.integral_neg]

theorem K0_t_neg(g t s:ℝ):K0 g (-t) s=K0 g t s:=by
  unfold K0
  simp only [mul_neg,bessel0_neg_actual]

theorem K1_t_neg(g t s:ℝ):K1 g (-t) s= -K1 g t s:=by
  unfold K1
  simp only [mul_neg,bessel1_neg_actual,neg_mul,intervalIntegral.integral_neg]

theorem Happly_even_t_neg(g t:ℝ)(f:H):Happly (evenKernel g) f (-t)=Happly (evenKernel g) f t:=by
  unfold Happly
  apply integral_congr_ae
  apply ae_of_all _
  intro s
  change K0 g (-t) s*f s=K0 g t s*f s
  rw [K0_t_neg]

theorem Happly_odd_t_neg(g t:ℝ)(f:H):Happly (oddKernel g) f (-t)= -Happly (oddKernel g) f t:=by
  unfold Happly
  rw [←integral_neg]
  apply integral_congr_ae
  apply ae_of_all _
  intro s
  change K1 g (-t) s*f s= -(K1 g t s*f s)
  rw [K1_t_neg,neg_mul]

def vacuumEven(g t:ℝ):ℝ:=(physicalQuotient g t+physicalQuotient g (-t))/2
def vacuumOdd(g t:ℝ):ℝ:=(physicalQuotient g t-physicalQuotient g (-t))/2

def vacuumEvenRead(g t:ℝ):ℝ:=K0 g t 0-4*g^2*Happly (evenKernel g) (physicalH g) t
def vacuumOddRead(g t:ℝ):ℝ:=
  8*g^2*Happly (oddKernel g) (evenForcing g) t-4*g^2*Happly (oddKernel g) (physicalH g) t
    -32*g^4*Happly (oddKernel g) (HOp (evenKernel g) (physicalH g)) t

theorem literal_vacuum_parity_decomp(g t:ℝ):
    physicalQuotient g t=vacuumEvenRead g t+vacuumOddRead g t:=by
  have S:=congrArg (fun b:B=>b t) (source_BCF g)
  change Kfull g t 0=K0 g t 0+8*g^2*Happly (oddKernel g) (evenForcing g) t at S
  rw [quotient_actual,full_apply_actual,S]
  unfold vacuumEvenRead vacuumOddRead
  ring

theorem actual_vacuum_even(g t:ℝ):vacuumEven g t=vacuumEvenRead g t:=by
  unfold vacuumEven
  rw [literal_vacuum_parity_decomp g t,literal_vacuum_parity_decomp g (-t)]
  unfold vacuumEvenRead vacuumOddRead
  rw [K0_t_neg,Happly_even_t_neg]
  simp_rw [Happly_odd_t_neg]
  ring

theorem actual_vacuum_odd(g t:ℝ):vacuumOdd g t=vacuumOddRead g t:=by
  unfold vacuumOdd
  rw [literal_vacuum_parity_decomp g t,literal_vacuum_parity_decomp g (-t)]
  unfold vacuumEvenRead vacuumOddRead
  rw [K0_t_neg,Happly_even_t_neg]
  simp_rw [Happly_odd_t_neg]
  ring

#print axioms actual_vacuum_even
#print axioms actual_vacuum_odd
end AdS5CFT4.Perturbative.BES.Cusp
