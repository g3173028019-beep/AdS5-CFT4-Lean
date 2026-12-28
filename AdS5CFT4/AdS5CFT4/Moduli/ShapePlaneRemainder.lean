import AdS5CFT4.Moduli.ShapePlaneMoments
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! The logarithm survives arbitrary genuine fifth-order errors at the
observation point and arbitrary bounded changes away from it. We do
not infer a contact logarithm merely from a separated distribution. -/
noncomputable section
namespace AdS5CFT4.Moduli.Shape
open Real Filter Set MeasureTheory
open scoped Topology
def fourthCut(r:ℝ):ℝ:=(Ioc (0:ℝ) 1).indicator (fun x:ℝ=>x^4) r
def residual(f:ℝ→ℝ)(a b d r:ℝ):ℝ:=f r-a-b*r^2-d*fourthCut r
theorem shell_bound {z r:ℝ}(zpos:0<z)(rp:0<r):|shell z r|≤40/r^5:=by
  let D:=z^2+r^2
  have dp:0<D:=by dsimp [D];positivity
  have za:z^2≤D:=le_add_of_nonneg_right (sq_nonneg _)
  have ra:r^2≤D:=le_add_of_nonneg_left (sq_nonneg _)
  have h:(24*z^2*r)/D^4≤24*r/D^3:=by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    convert mul_le_mul_of_nonneg_right za (show 0≤24*r*D^3 by positivity) using 1 <;>ring
  calc |shell z r|≤|16*r/D^3|+|24*z^2*r/D^4|:=abs_sub _ _
       _≤16*r/D^3+24*r/D^3:=by rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)];linarith
       _≤40/r^5:=by
         rw [←add_div];apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
         have k:=pow_le_pow_left₀ (sq_nonneg r) ra 3
         nlinarith only [k]
theorem envelope_from_taylor (f:ℝ→ℝ)(a b d M C:ℝ)(bounded:∀r,|f r|≤M)
    (local5:∀r∈Ioc (0:ℝ) 1,|f r-a-b*r^2-d*r^4|≤C*r^5):
    ∃B:ℝ,0≤B ∧ ∀r:ℝ,0<r→|residual f a b d r|≤B*r^5/(1+r^2):=by
  let B:=2*(|C|+|M|+|a|+|b|)
  have Bp:0≤B:=by dsimp [B];positivity
  refine ⟨B,Bp,fun r rp=>?_⟩
  have den:0<1+r^2:=by positivity
  apply (le_div_iff₀ den).mpr
  by_cases hin:r≤1
  · have E:residual f a b d r=f r-a-b*r^2-d*r^4:=by simp [residual,fourthCut,Set.indicator_of_mem (show r∈Ioc 0 1 from ⟨rp,hin⟩)]
    have rq:r^2≤1:=by nlinarith [mul_nonneg (sub_nonneg.mpr hin) (show 0≤1+r by positivity)]
    have h:=mul_le_mul_of_nonneg_right (local5 r ⟨rp,hin⟩) den.le
    rw [E];apply h.trans
    have g:C*(1+r^2)≤B:=by
      calc _≤|C| *(1+r^2):=mul_le_mul_of_nonneg_right (le_abs_self _) den.le
           _≤|C| *2:=mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
           _≤B:=by dsimp [B];linarith [abs_nonneg M,abs_nonneg a,abs_nonneg b]
    convert mul_le_mul_of_nonneg_right g (pow_nonneg rp.le 5) using 1 <;> ring
  · have ro:1<r:=lt_of_not_ge hin
    have rq:1≤r^2:=by nlinarith [sq_nonneg (r-1)]
    have E:residual f a b d r=f r-a-b*r^2:=by simp [residual,fourthCut,hin]
    have R:|residual f a b d r|≤(|M|+|a|+|b|)*r^2:=by
      rw [E]
      calc |f r-a-b*r^2|≤|f r|+|a|+|b*r^2|:=(abs_sub (f r-a) (b*r^2)).trans (add_le_add (abs_sub (f r) a) (le_refl (|b*r^2|)))
           _≤|M|+|a|+|b| *r^2:=by rw [abs_mul,abs_of_nonneg (sq_nonneg r)];linarith only [(bounded r).trans (le_abs_self M)]
           _≤_:=by nlinarith only [mul_nonneg (show 0≤|M|+|a| by positivity) (sub_nonneg.mpr rq)]
    have h:=mul_le_mul_of_nonneg_right R den.le
    apply h.trans
    have rpow:r^2*(1+r^2)≤2*r^5:=by
      nlinarith only [mul_nonneg (sub_nonneg.mpr rq) (sq_nonneg r),mul_nonneg (pow_nonneg rp.le 4) (sub_nonneg.mpr ro.le)]
    have k:=mul_le_mul_of_nonneg_left rpow (show 0≤|M|+|a|+|b| by positivity)
    dsimp [B];nlinarith only [k,mul_nonneg (abs_nonneg C) (pow_nonneg rp.le 5)]
theorem remainder_bound (f:ℝ→ℝ)(a b d B:ℝ)(bp:0≤B)
    (h:∀r:ℝ,0<r→|residual f a b d r|≤B*r^5/(1+r^2)) {z:ℝ}(zp:0<z):
    |∫r in Ioi 0,shell z r*residual f a b d r|≤∫r in Ioi (0:ℝ),40*B*(1+r^2)⁻¹:=by
  rw [←Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (f:=fun r=>shell z r*residual f a b d r) (integrable_inv_one_add_sq.integrableOn.const_mul (40*B))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (rp:0<r)
  rw [Real.norm_eq_abs,abs_mul]
  have k:=mul_le_mul (shell_bound zp rp) (h r rp) (abs_nonneg _) (by positivity)
  convert k using 1 <;> field_simp [rp.ne',show 1+r^2≠0 by positivity] <;>ring
#print axioms envelope_from_taylor
#print axioms remainder_bound
end AdS5CFT4.Moduli.Shape
