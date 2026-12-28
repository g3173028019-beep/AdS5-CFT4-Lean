import AdS5CFT4.Perturbative.QSCAnalyticParityDivision
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! An even analytic amplitude cannot have a nonzero
finite limit after multiplication by a real power
strictly between successive even orders along an
actual unbounded rapidity sequence. Repeated true
analytic division, rather than a formal parity
assertion, establishes the result. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Transfer
open Complex Real Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def amplified(z:ℕ→ℂ)(e:ℝ)(f:ℂ→ℂ)(n:ℕ):ℂ:=z n^(e:ℂ)*f ((z n)⁻¹)

theorem negative_power_zero(z:ℕ→ℂ)(W:Tendsto (fun n=>(z n)⁻¹) atTop (𝓝 0))
    (e:ℝ)(E:e<0):Tendsto (fun n=>z n^(e:ℂ)) atTop (𝓝 0):=by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have V:Tendsto (fun n=>‖(z n)⁻¹‖) atTop (𝓝 0):=by simpa using W.norm
  have B:=V.rpow_const_nhds_zero (neg_pos.mpr E)
  apply B.congr
  intro n
  rw [norm_inv,←Real.rpow_neg_eq_inv_rpow,neg_neg,norm_cpow_real]

theorem negative_amplified_zero(z:ℕ→ℂ)(W:Tendsto (fun n=>(z n)⁻¹) atTop (𝓝 0))
    (e:ℝ)(E:e<0)(f:ℂ→ℂ)(F:ContinuousAt f 0):Tendsto (amplified z e f) atTop (𝓝 0):=by
  have T: Tendsto (fun n:ℕ=>z n^(e:ℂ)*f ((z n)⁻¹)) atTop (𝓝 (0*f 0)):=by
    exact (negative_power_zero z W e E).mul (F.tendsto.comp W)
  rw [zero_mul] at T
  exact T

theorem positive_amplified_constant_zero(z:ℕ→ℂ)(W:Tendsto (fun n=>(z n)⁻¹) atTop (𝓝 0))
    (Z:∀n,z n≠0)(e:ℝ)(E:0<e)(f:ℂ→ℂ)(F:ContinuousAt f 0)
    (c:ℂ)(L:Tendsto (amplified z e f) atTop (𝓝 c)):f 0=0:=by
  have V: Tendsto (fun n=>(z n)^(((-e:ℝ):ℂ))) atTop (𝓝 0):=negative_power_zero z W (-e) (neg_lt_zero.mpr E)
  have J:=V.mul L
  rw [zero_mul] at J
  have T:Tendsto (fun n=>f (z n)⁻¹) atTop (𝓝 0):=by
    apply J.congr
    intro n
    change z n^(((-e:ℝ):ℂ))*(z n^(e:ℂ)*f ((z n)⁻¹))=_
    rw [←mul_assoc,←cpow_add _ _ (Z n),Complex.ofReal_neg,neg_add_cancel,cpow_zero,one_mul]
  exact tendsto_nhds_unique (F.tendsto.comp W) T

theorem strip_even_amplified(z:ℕ→ℂ)(Z:∀n,z n≠0)(e:ℝ)(f h:ℂ→ℂ)
    (F:∀w,f w=w^2*h w):
    amplified z e f=amplified z (e-2) h:=by
  funext n
  unfold amplified
  rw [F,Complex.ofReal_sub,Complex.ofReal_ofNat,cpow_sub _ _ (Z n)]
  have J:(z n)^(2:ℂ)=(z n)^2:=by norm_cast
  rw [J,inv_pow,div_eq_mul_inv,mul_assoc]

theorem even_amplified_limit_zero(z:ℕ→ℂ)(W:Tendsto (fun n=>(z n)⁻¹) atTop (𝓝 0))
    (Z:∀n,z n≠0)(k:ℕ)(e:ℝ)(E:2*(k:ℝ)<e)(E':e<2*(k:ℝ)+2)
    (f:ℂ→ℂ)(F:AnalyticAt ℂ f 0)(P:Function.Even f)(c:ℂ)
    (L:Tendsto (amplified z e f) atTop (𝓝 c)):c=0:=by
  induction k generalizing e f with
  | zero =>
    have E0:0<e:=by simpa using E
    have E1:e-2<0:=by simp at E';linarith
    obtain ⟨h,A,_,J⟩:=analytic_even_divide_two f F P (positive_amplified_constant_zero z W Z e E0 f F.continuousAt c L)
    rw [strip_even_amplified z Z e f h J] at L
    exact tendsto_nhds_unique L (negative_amplified_zero z W _ E1 h A.continuousAt)
  | succ k ih =>
    have E0:0<e:=by linarith [show 0≤(k+1:ℕ) by positivity]
    obtain ⟨h,A,B,J⟩:=analytic_even_divide_two f F P (positive_amplified_constant_zero z W Z e E0 f F.continuousAt c L)
    rw [strip_even_amplified z Z e f h J] at L
    apply ih (e-2) (by push_cast at E;linarith) (by push_cast at E';linarith) h A B L

#print axioms negative_amplified_zero
#print axioms even_amplified_limit_zero
end AdS5CFT4.Perturbative.QSC.Transfer
