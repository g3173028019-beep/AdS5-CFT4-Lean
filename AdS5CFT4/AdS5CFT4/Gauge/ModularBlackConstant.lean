import AdS5CFT4.Gauge.ModularBlackAction
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Data.PNat.Equiv
/-! Actual thermal coefficient's mean over θ/(2π) uses
the modular lattice constant term (not a fitted genus ansatz).
Fixed-N physical λ=4πN/Imτ. The genus-one normalization is
derived with measured ζ(2)=π²/6. -/
noncomputable section
namespace AdS5CFT4.Gauge.ModularBlack
open Real UpperHalfPlane MeasureTheory
open scoped MatrixGroups UpperHalfPlane
open AdS5CFT4.Localization.IIBR4Lattice (point E modular)
open AdS5CFT4.Localization.IIBR4Constant (constant zeta)
def lam(N:ℕ)(τ:ℍ):ℝ:=colorRadius N/τ.im
theorem radius_pos {N:ℕ}(hN:0<N):0<colorRadius N:=by unfold colorRadius;positivity
theorem mod_zeta2:zeta 2=π^2/6:=by
  have H:HasSum (fun n:ℕ=>1/((n:ℝ)+1)^2) (π^2/6):=by
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  unfold zeta
  rw [←Equiv.pnatEquivNat.symm.tsum_eq]
  convert H.tsum_eq using 1
  apply tsum_congr
  intro n
  change 1/(((↑(Equiv.pnatEquivNat.symm n):ℕ):ℝ))^2=1/((n:ℝ)+1)^2
  simp [Equiv.pnatEquivNat]
theorem actual_const_relative {N:ℕ}(hN:0<N){y:ℝ}(hy:0<y):
    (∫x in (0:ℝ)..1,relativeN N (point x y hy))=
      15*zeta 3/(8*(colorRadius N/y)*sqrt (colorRadius N/y))+
      5*sqrt (colorRadius N/y)/(128*(N:ℝ)^2):=by
  have K:=radius_pos hN
  have Q:sqrt (colorRadius N/y)=sqrt (colorRadius N)/sqrt y:=sqrt_div K.le _
  have C:∀x:ℝ,relativeN N (point x y hy)=
      (15/(16*colorRadius N*sqrt (colorRadius N)))*E (point x y hy):=by
    intro x;unfold relativeN;ring
  simp_rw [C]
  rw [intervalIntegral.integral_const_mul,constant hy,mod_zeta2,Q]
  have H:sqrt (colorRadius N)^2=colorRadius N:=sq_sqrt K.le
  have Y:sqrt y^2=y:=sq_sqrt hy.le
  have N0:(N:ℝ)≠0:=by positivity
  field_simp [K.ne',hy.ne',(sqrt_pos.mpr K).ne',(sqrt_pos.mpr hy).ne',N0,Real.pi_ne_zero]
  rw [H,Y] <;>unfold colorRadius <;>ring
theorem S_on_imaginary {y:ℝ}(hy:0<y):
    (ModularGroup.S • point 0 y hy).im=1/y:=by
  rw [UpperHalfPlane.modular_S_smul]
  simp only [UpperHalfPlane.mk_im,Complex.inv_im,Complex.neg_im,neg_neg,Complex.normSq_neg,
    UpperHalfPlane.coe_im,Complex.normSq_apply,UpperHalfPlane.coe_re]
  change y/((-0:ℝ)*(-0)+(-y)*(-y))=1/y
  field_simp [hy.ne'] <;>ring
theorem physical_S_lambda {N:ℕ}(hN:0<N){y:ℝ}(hy:0<y):
    lam N (ModularGroup.S • point 0 y hy)*lam N (point 0 y hy)=colorRadius N^2 :=by
  unfold lam
  rw [S_on_imaginary hy]
  change colorRadius N/(1/y)*(colorRadius N/y)=colorRadius N^2
  field_simp [hy.ne'] <;>ring
theorem full_thermal_S_invariant (N:ℕ)(τ:ℍ):
    relativeN N (ModularGroup.S • τ)=relativeN N τ:=by
  unfold relativeN
  rw [modular]
#print axioms actual_const_relative
#print axioms physical_S_lambda
#print axioms full_thermal_S_invariant
end AdS5CFT4.Gauge.ModularBlack
