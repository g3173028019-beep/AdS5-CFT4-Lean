import AdS5CFT4.Protected.S5HeatTracePoisson
/-! The exact rescaled Gaussian lattice moment differs from its
zero Fourier mode by a genuinely summable order-h^4 bound.
This is sufficiently strong for the first two heat coefficients
and does not require manipulating a differentiated theta series. -/
noncomputable section
namespace AdS5CFT4.Protected.S5Heat
open MeasureTheory Real Complex Polynomial
open AdS5CFT4.Localization.SphereYMHeat
open scoped SchwartzMap FourierTransform

def dualTail(k:ℕ)(h:ℝ)(n:ℤ):ℂ:=if n=0 then 0 else 𝓕 (base k) ((n:ℝ)/h)
def p4:ℤ→ℝ:=fun n=>1/(n:ℝ)^4
lemma p4_summable:Summable p4:=Real.summable_one_div_int_pow.mpr (by decide)
lemma p4_nonneg(n:ℤ):0≤p4 n:=by unfold p4;positivity

theorem dual_tail_pointwise(k:ℕ):
 ∃ C:ℝ,0<C∧∀h:ℝ,0<h→∀n:ℤ,‖dualTail k h n‖≤C*h^4*p4 n:=by
 obtain ⟨C,hC,B⟩:=
   (𝓕 (base k)).decay 4 0
 refine ⟨C,hC,?_⟩
 intro h H n
 by_cases E:n=0
 · simp [dualTail,E,p4]
 rw [dualTail,if_neg E,p4]
 have A:(n:ℝ)≠0:=by exact_mod_cast E
 have K:=B ((n:ℝ)/h)
 simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,abs_div,abs_of_pos H] at K
 have Z:|(n:ℝ)|^4=(n:ℝ)^4:=by rw [←abs_pow,abs_of_nonneg (by positivity)]
 rw [div_pow,Z] at K
 have J:0<(n:ℝ)^4:=by positivity
 rw [mul_one_div]
 apply (le_div_iff₀ J).mpr
 calc
   ‖(𝓕 (base k)) ((n:ℝ)/h)‖*(n:ℝ)^4 = ((n:ℝ)^4/h^4*‖(𝓕 (base k)) ((n:ℝ)/h)‖)*h^4:=by
      field_simp [H.ne'] <;>ring
   _≤C*h^4:=mul_le_mul_of_nonneg_right K (by positivity)

theorem actual_lattice_error(k:ℕ):
 ∃ C:ℝ,0≤C∧∀h:ℝ,0<h→‖lattice k h-𝓕 (base k) 0‖≤C*h^4:=by
 obtain ⟨C,hC,B⟩:=dual_tail_pointwise k
 refine ⟨C*∑' n:ℤ,p4 n,mul_nonneg hC.le (tsum_nonneg p4_nonneg),?_⟩
 intro h H
 have M:Summable (fun n:ℤ=>‖dualTail k h n‖):=
   Summable.of_nonneg_of_le (fun n=>norm_nonneg _) (B h H) (p4_summable.mul_left (C*h^4))
 have E(n:ℤ):𝓕 (base k) ((n:ℝ)/h)=
    dualTail k h n+(if n=0 then 𝓕 (base k) 0 else 0):=by
   by_cases Z:n=0 <;>simp [dualTail,Z]
 rw [actual_lattice_poisson k h H]
 simp_rw [E]
 rw [M.of_norm.tsum_add ((hasSum_ite_eq (0:ℤ) (𝓕 (base k) 0)).summable)]
 simp only [tsum_ite_eq,add_sub_cancel_right]
 calc
   ‖∑' n:ℤ,dualTail k h n‖≤∑' n:ℤ,‖dualTail k h n‖:=norm_tsum_le_tsum_norm M
   _≤∑' n:ℤ,C*h^4*p4 n:=M.tsum_le_tsum (B h H) (p4_summable.mul_left _)
   _=(C*∑' n:ℤ,p4 n)*h^4:=by rw [tsum_mul_left];ring

#print axioms actual_lattice_error
end AdS5CFT4.Protected.S5Heat
