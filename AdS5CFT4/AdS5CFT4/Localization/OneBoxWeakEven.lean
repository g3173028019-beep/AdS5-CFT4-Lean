import AdS5CFT4.Localization.OneBoxWeakCoefficient
/-! The actual source response is even in the common Cartan scale:
a real change of residue coordinate suffices, with no independence
or spurious odd Gaussian expansion. The actual first derivative
vanishes at zero, leaving the second-scale coefficient as the first
coupling-dependent derivative. -/
noncomputable section
open MeasureTheory
namespace AdS5CFT4.Localization.OneBox

local instance (N:ℕ):IsFiniteMeasure (weylMeasure N):=by
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero:(1:ℝ)≠0)).1
  apply Integrable.of_integral_ne_zero
  rw [MassLinear.measure_one]
  exact (partition_pos N).ne'

theorem kernel_scale_even{N:ℕ}(s:ℝ)(a:cartan N):
    (∫u:ℝ,positiveKernel (scaled (-s) a) u)=(∫u:ℝ,positiveKernel (scaled s a) u):=by
  have E(u:ℝ):positiveKernel (scaled (-s) a) u=positiveKernel (scaled s a) (-u):=by
    unfold positiveKernel scaled
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    unfold profile
    rw [show u-(-s)*a i= -(-u-s*a i) by ring,neg_sq]
  simp_rw [E]
  exact integral_neg_eq_self (μ:=volume) (fun u:ℝ↦positiveKernel (scaled s a) u)

theorem measured0_even(N:ℕ)(s:ℝ):measured0 N (-s)=measured0 N s:=by
  unfold measured0 weak0
  rw [integral_prod _ (joint_integrable N (-s)),integral_prod _ (joint_integrable N s)]
  simp_rw [jointKernel,kernel_scale_even]

theorem weakMass_first_zero{N:ℕ}(N0:0<N):deriv (weakMass N) 0=0:=by
  have D:HasDerivAt (measured0 N) (measured1 N 0) (0:ℝ):=first_measured N0 (by norm_num)
  have D':HasDerivAt (measured0 N) (measured1 N 0) (-(0:ℝ)):=by simpa using D
  have E:=D'.comp (0:ℝ) (hasDerivAt_neg (0:ℝ))
  simp only [neg_zero,Function.comp_def] at E
  have H:(fun s:ℝ↦measured0 N (-s))=measured0 N:=funext (measured0_even N)
  rw [H] at E
  have T:=D.deriv.symm.trans E.deriv
  have K:measured1 N 0=0:=by linarith
  unfold weakMass
  rw [deriv_div_const,deriv_const_mul_field,D.deriv,K,mul_zero,zero_div]

#print axioms weakMass_first_zero
end AdS5CFT4.Localization.OneBox
