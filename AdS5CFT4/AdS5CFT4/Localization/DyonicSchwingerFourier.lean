import AdS5CFT4.Localization.DyonicSchwingerElectric
import AdS5CFT4.Localization.SphereU1HeatSpectrum
/-! True complete Fourier double sum for the Wilson representative:
absolute Gaussian product majorant and actual Poisson row reindex.
Both the original positive kernel and the Fourier series converge. -/
noncomputable section
open Real Complex UpperHalfPlane Matrix
open scoped MatrixGroups UpperHalfPlane
namespace AdS5CFT4.Localization.DyonicSchwinger
open IIBR4Lattice
abbrev Pair:=ℤ×ℤ

def mode(y t1 t2 t3 x:ℝ)(p:Pair):ℂ:=
    (electricPref y t1 t2 t3 p.1:ℂ)*(fourierWeight y t2 p.2:ℂ)*phase x p.1 p.2

theorem phase_unit(x:ℝ)(n k:ℤ):‖phase x n k‖=1:=by
  unfold phase
  rw [Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

theorem pref_nonnegative(y t1 t2 t3:ℝ)(n:ℤ):0 ≤ electricPref y t1 t2 t3 n:=by
  unfold electricPref;split <;>positivity
theorem mode_norm(y t1 t2 t3 x:ℝ)(p:Pair):
    ‖mode y t1 t2 t3 x p‖=electricPref y t1 t2 t3 p.1*fourierWeight y t2 p.2:=by
  unfold mode
  rw [norm_mul,norm_mul,phase_unit,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (pref_nonnegative _ _ _ _ _)]
  unfold fourierWeight
  rw [Real.norm_of_nonneg (exp_pos _).le]

theorem gaussian_pref {y t1 t2 t3:ℝ}(Y:0<y)(T:0<t2)(U:0 ≤ t3)(A:0 ≤ t1)(n:ℤ):
    electricPref y t1 t2 t3 n ≤ Real.exp (-(π*y*(t2+t3)*(n:ℝ)^2)):=by
  unfold electricPref
  split
  · positivity
  · apply Real.exp_le_exp.mpr
    have N:0 ≤ t1*y/π:=by positivity
    rw [neg_mul,neg_div]
    linarith only [N]

theorem pref_sum {y t1 t2 t3:ℝ}(Y:0<y)(T:0<t2)(U:0 ≤ t3)(A:0 ≤ t1):
    Summable (electricPref y t1 t2 t3):=
  (SphereU1HeatSpectrum.gauss_sum (c:=π*y*(t2+t3)) (by positivity)).of_nonneg_of_le
    (pref_nonnegative _ _ _ _) (gaussian_pref Y T U A)

theorem weight_sum {y t2:ℝ}(Y:0<y)(T:0<t2):Summable (fourierWeight y t2):=by
  unfold fourierWeight
  simpa [neg_div,neg_mul] using SphereU1HeatSpectrum.gauss_sum (c:=π*y/t2) (by positivity)

theorem mode_norm_sum {y t1 t2 t3:ℝ}(Y:0<y)(T:0<t2)(U:0 ≤ t3)(A:0 ≤ t1):
    Summable (fun p:Pair↦electricPref y t1 t2 t3 p.1*fourierWeight y t2 p.2):=
  (pref_sum Y T U A).mul_of_nonneg (weight_sum Y T) (pref_nonnegative _ _ _ _) (fun _↦(exp_pos _).le)

theorem mode_sum {y t1 t2 t3:ℝ}(Y:0<y)(T:0<t2)(U:0 ≤ t3)(A:0 ≤ t1)(x:ℝ):
    Summable (mode y t1 t2 t3 x):=
  .of_norm (by simpa only [mode_norm] using mode_norm_sum Y T U A)

theorem actual_electric_fourier {y t1 t2 t3:ℝ}(Y:0<y)(T:0<t2)(U:0 ≤ t3)(A:0 ≤ t1)(x:ℝ):
    (theta 1 (point x y Y) t1 t2 t3:ℂ)=
      ((Real.sqrt (t2/y):ℂ)⁻¹)*∑'p:Pair,mode y t1 t2 t3 x p:=by
  let z:=point x y Y
  have H:Summable (fun p:Pair↦heat 1 z t1 t2 t3 ![p.1,p.2]):=
    (absolute 1 z A T U).comp_injective (finTwoArrowEquiv ℤ).symm.injective
  have R:Summable (fun p:Pair↦(heat 1 z t1 t2 t3 ![p.1,p.2]:ℂ)):=by
    apply Summable.of_norm
    have E(p:Pair):‖(heat 1 z t1 t2 t3 ![p.1,p.2]:ℂ)‖=heat 1 z t1 t2 t3 ![p.1,p.2]:=by
      rw [Complex.norm_real,Real.norm_of_nonneg (heat_bound 1 z A T U _).1]
    simpa only [E] using H
  unfold theta
  rw [←(finTwoArrowEquiv ℤ).symm.tsum_eq (fun v:Lattice↦heat 1 (point x y Y) t1 t2 t3 v),
    finTwoArrowEquiv_symm_apply,Complex.ofReal_tsum,R.tsum_prod,(mode_sum Y T U A x).tsum_prod]
  calc
    _=∑'n:ℤ,((Real.sqrt (t2/y):ℂ)⁻¹)*(electricPref y t1 t2 t3 n:ℂ)*
      ∑'k:ℤ,(fourierWeight y t2 k:ℂ)*phase x n k:=by
      apply tsum_congr;intro n
      exact electric_poisson_row Y T x t1 t3 n
    _=_:=by unfold mode;simp_rw [mul_assoc,tsum_mul_left]

#print axioms mode_sum
#print axioms actual_electric_fourier
end AdS5CFT4.Localization.DyonicSchwinger
