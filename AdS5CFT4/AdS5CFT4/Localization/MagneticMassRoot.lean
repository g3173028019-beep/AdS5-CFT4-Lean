import AdS5CFT4.Localization.HalfShiftBarnesDerivative
import AdS5CFT4.Localization.HalfShiftBarnesConstant
import AdS5CFT4.Localization.HalfShiftBarnesContinuity
import AdS5CFT4.Localization.MagneticEquatorMass
/-! # Actual local magnetic mass-relative log curvature
The two physical ordered roots of an unordered pair have opposite
real shifts, and their north and south pole factors are conjugate.
The equator contributes only for a root of magnetic difference one.
We keep the exact relative m=0 normalization of the Weierstrass factors;
the entire quadratic polynomial part of Barnes G is common with the
nonmagnetic partition and drops out of the relative log response. -/
open Real
noncomputable section
namespace AdS5CFT4.Localization.MagneticMassRoot
open HalfShiftBarnes MagneticEquatorMass
def shift (cross:Bool):ℝ := if cross then 1/2 else 0
def lgPair (cross:Bool)(y m:ℝ) :=
  2*(delta (shift cross) y m+delta (-shift cross) y m)+(if cross then lg y m else 0)
def lsPair (cross:Bool)(y m:ℝ) :=
  2*(slope (shift cross) y m+slope (-shift cross) y m)+(if cross then ls y m else 0)
def lcPair (cross:Bool)(y m:ℝ) :=
  2*(curvature (shift cross) y m+curvature (-shift cross) y m)+(if cross then lc y m else 0)
def insertPair(cross:Bool)(y:ℝ) :=
  2*(kernel (shift cross) y+kernel (-shift cross) y)+(if cross then π^2/(cosh (π*y))^2 else 0)

theorem shift_valid(cross:Bool):|shift cross|≤1/2:=by cases cross <;> norm_num [shift]
theorem neg_shift_valid(cross:Bool):|-shift cross|≤1/2:=by rw [abs_neg];exact shift_valid cross

theorem first(cross:Bool)(y m:ℝ):HasDerivAt (lgPair cross y) (lsPair cross y m) m:=by
  have A:=(((delta_first (shift_valid cross) y m).add (delta_first (neg_shift_valid cross) y m)).const_mul 2)
  cases cross
  · convert A using 1
    · funext z;simp [lgPair]
    · simp [lsPair]
  · convert A.fun_add (log_first y m) using 1
    · rfl
    · rfl

theorem second(cross:Bool)(y m:ℝ):HasDerivAt (lsPair cross y) (lcPair cross y m) m:=by
  have A:=(((slope_second (shift_valid cross) y m).add (slope_second (neg_shift_valid cross) y m)).const_mul 2)
  cases cross
  · convert A using 1
    · funext z;simp [lsPair]
    · simp [lcPair]
  · convert A.fun_add (log_second y m) using 1
    · rfl
    · rfl

@[simp] theorem lg_zero(cross:Bool)(y:ℝ):lgPair cross y 0=0:=by
  cases cross <;> simp [lgPair,lg] <;> ring
@[simp] theorem ls_zero(cross:Bool)(y:ℝ):lsPair cross y 0=0:=by cases cross <;> simp [lsPair,ls]

theorem pair_hessian(cross:Bool)(y:ℝ):deriv (deriv (lgPair cross y)) 0=insertPair cross y:=by
  rw [show deriv (lgPair cross y)=lsPair cross y from funext (fun m ↦(first cross y m).deriv),(second cross y 0).deriv]
  cases cross <;> simp [lcPair,insertPair,curvature_zero,lc] <;> ring

theorem crossing_zero_pair:insertPair true 0=π^2-8*log 2:=by
  simp only [insertPair,shift,if_true,mul_zero,cosh_zero,one_pow,div_one]
  linarith [crossing_zero]

theorem neutral_zero_pair:insertPair false 0=0:=by simp [insertPair,shift,kernel_unshifted_zero]

theorem insert_continuous(cross:Bool):Continuous (insertPair cross):=by
  have A:=((kernel_continuous (shift_valid cross)).add (kernel_continuous (neg_shift_valid cross))).const_mul 2
  have C:Continuous (fun y:ℝ ↦π^2/(cosh (π*y))^2):=continuous_const.div₀
    (by fun_prop) (fun y↦pow_ne_zero _ (cosh_pos _).ne')
  cases cross
  · convert A using 1
    funext z;simp [insertPair]
  · convert A.add C using 1
    rfl

theorem insert_bound(cross:Bool)(y:ℝ):
    |insertPair cross y|≤4*(5+12*|y|)*MassKernel.moment 2+π^2:=by
  have A:=kernel_linear (shift_valid cross) y
  have B:=kernel_linear (neg_shift_valid cross) y
  have D:0≤π^2/(cosh (π*y))^2:=by positivity
  have E:π^2/(cosh (π*y))^2≤π^2:=by
    rw [div_le_iff₀ (by positivity)]
    have C:=one_le_pow₀ (one_le_cosh (π*y)) (n:=2)
    nlinarith [mul_nonneg (sq_nonneg π) (sub_nonneg.mpr C)]
  unfold insertPair
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ))]
  have H:=abs_add_le (kernel (shift cross) y) (kernel (-shift cross) y)
  cases cross <;> simp [abs_of_nonneg D] <;> nlinarith

#print axioms pair_hessian
#print axioms crossing_zero_pair
#print axioms insert_bound
end AdS5CFT4.Localization.MagneticMassRoot
