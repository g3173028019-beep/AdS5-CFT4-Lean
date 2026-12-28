import AdS5CFT4.Moduli.D3ExteriorDictionary
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The coefficients are exact observable asymptotic limits of the
warp itself. This proves identifiability from the exterior field, not
from being handed a particular expansion. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multipoles
open Filter Finset
open scoped Topology BigOperators
def weight (R:ℝ)(j:ℕ):ℂ:=((R⁻¹:ℝ):ℂ)^j
def measured (F:ℝ→ℂ)(A:ℕ→ℂ)(k:ℕ)(R:ℝ):ℂ:=
  (R:ℂ)^k*(F R-∑j∈range k,A j*weight R j)

theorem weight_norm {R:ℝ}(h:0<R)(j:ℕ):‖weight R j‖=R⁻¹^j :=by
  simp [weight,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h]
theorem shifted_summable {A:ℕ→ℂ}{B:ℝ}(hb:0<B)(atB:Summable (fun j↦A j*weight B j))(k:ℕ):
    Summable (fun j↦‖A (j+k)‖*B⁻¹^j) :=by
  have sh:Summable (fun j:ℕ↦‖A (j+k)*weight B (j+k)‖):=(summable_nat_add_iff k).mpr atB.norm
  apply (sh.mul_right (B^k)).congr; intro j
  rw [norm_mul,weight_norm hb,pow_add]
  calc
    _ = (‖A (j+k)‖*B⁻¹^j)*(B⁻¹*B)^k:=by rw [mul_pow];ring
    _ = _ :=by simp [hb.ne']

theorem tail_limit {A:ℕ→ℂ}{B:ℝ}(hb:0<B)(atB:Summable (fun j↦A j*weight B j))(k:ℕ):
    Tendsto (fun R:ℝ↦∑'j:ℕ,A (j+k)*weight R j) atTop (𝓝 (A k)) :=by
  have wt:Tendsto (fun R:ℝ↦((R⁻¹:ℝ):ℂ)) atTop (𝓝 0) :=by
    simpa only [Function.comp_def,Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have point (j:ℕ):Tendsto (fun R:ℝ↦A (j+k)*weight R j) atTop (𝓝 (if j=0 then A k else 0)) :=by
    by_cases h:j=0
    · subst j;simp [weight]
    · simpa [weight,h,zero_pow h] using (wt.pow j).const_mul (A (j+k))
  have bound:∀ᶠ R:ℝ in atTop,∀j:ℕ,‖A (j+k)*weight R j‖≤‖A (j+k)‖*B⁻¹^j :=by
    filter_upwards [eventually_ge_atTop B] with R hR
    intro j;rw [norm_mul,weight_norm (hb.trans_le hR)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr (hb.le.trans hR))
      (by simpa using one_div_le_one_div_of_le hb hR) _) (norm_nonneg _)
  simpa using tendsto_tsum_of_dominated_convergence (shifted_summable hb atB k) point bound

theorem tail_exact {F:ℝ→ℂ}{A:ℕ→ℂ}{R:ℝ}(hr:0<R)(sum:HasSum (fun j↦A j*weight R j) (F R))(k:ℕ):
    measured F A k R=∑'j:ℕ,A (j+k)*weight R j :=by
  have e:=sum.summable.sum_add_tsum_nat_add k
  rw [sum.tsum_eq] at e
  have t:(F R-∑j∈range k,A j*weight R j)=∑'j:ℕ,A (j+k)*weight R (j+k) :=by
    linear_combination -e
  rw [measured,t,←tsum_mul_left];apply tsum_congr;intro j
  simp only [weight,pow_add,Complex.ofReal_inv]
  have nz:(R:ℂ)≠0:=by exact_mod_cast hr.ne'
  calc
    _ = (A (j+k)*(R:ℂ)⁻¹^j)*((R:ℂ)*(R:ℂ)⁻¹)^k :=by rw [mul_pow];ring
    _ = _ :=by simp [nz]

theorem measured_limit {F:ℝ→ℂ}{A:ℕ→ℂ}{B:ℝ}(hb:0<B)
    (s:∀R:ℝ,B≤R→HasSum (fun j↦A j*weight R j) (F R))(k:ℕ):
    Tendsto (measured F A k) atTop (𝓝 (A k)) :=by
  apply (tail_limit hb (s B le_rfl).summable k).congr'
  filter_upwards [eventually_ge_atTop B] with R hR using (tail_exact (hb.trans_le hR) (s R hR) k).symm

def measuredWarp {K:ℕ}(h:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(o:FiveSphere)(R:ℝ):ℂ:=
  ((R^4*(multiWarp h P Q (R • (o:D3Transverse))-h):ℝ):ℂ)
theorem from_actual_exterior {K:ℕ}(h:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(o:FiveSphere)(k:ℕ):
    Tendsto (measured (measuredWarp h P Q o) (moment P Q (realDirection o)) k) atTop
      (𝓝 (moment P Q (realDirection o) k)) :=by
  let B:=1+∑a,‖P a‖
  have bp:0<B:=by dsimp [B];positivity
  apply measured_limit bp _ k
  intro R hR
  have exterior (a:Fin K):‖P a‖<R:=by
    have l:=single_le_sum (f:=fun i:Fin K↦‖P i‖) (fun b _↦norm_nonneg _) (mem_univ a)
    dsimp [B] at hR; linarith
  simpa only [weight,one_div,measuredWarp] using multicentre_exterior h P Q o exterior

#print axioms from_actual_exterior
end AdS5CFT4.Moduli.Multipoles
