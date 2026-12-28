import AdS5CFT4.Protected.GlobalKKCubicResonance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! The nonextremal hypothesis of the global scalar resonance
vanishing theorem is substantive. The actual bare scalar radial
cubic overlap in the extremal Δ2+Δ2→Δ4 ground-state channel is
positive at the exact resonant frequency. This is not an assertion
of a physical nonzero extremal IIB vertex: its on-shell coefficient,
operator redefinition and boundary terms belong to separate physics. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalKKResonance
open Real Polynomial MeasureTheory AdS5CFT4.Moduli.GlobalKG
open scoped Polynomial Interval

def ground(Δ:ℝ)(hp:2≤Δ):Label:=⟨Δ,0,0,hp⟩
def a2:Label:=ground 2 (by norm_num)
def a4:Label:=ground 4 (by norm_num)

lemma poly_ground {Δ:ℝ}(hp:2≤Δ):poly Δ 0 0=1:=by
 ext j
 change (poly Δ 0 0).coeff j=(1:ℝ[X]).coeff j
 cases j with
 | zero=>simp [normalized_mode]
 | succ j=>rw [(exact_polynomial_degree (by linarith : 0<Δ) 0 0).2 (j+1) (by omega),
                Polynomial.coeff_one,if_neg (Nat.succ_ne_zero j)]
lemma ground_wave2(x:ℝ):wave a2 x=1-x:=by
 unfold wave a2 ground mode AdS4CFT3.GlobalSpectrum.prefactor
 simp [poly_ground (by norm_num : 2≤(2:ℝ))]
lemma ground_wave4(x:ℝ):wave a4 x=(1-x)^2:=by
 unfold wave a4 ground mode AdS4CFT3.GlobalSpectrum.prefactor
 norm_num [poly_ground (by norm_num : 2≤(4:ℝ)),Real.rpow_natCast]

theorem true_extremal_resonance:frequency a4=frequency a2+frequency a2:=by
 norm_num [frequency,omega,a2,a4,ground]

theorem actual_extremal_overlap(L:ℝ):cubicOverlap L a2 a2 a4=L^5/12:=by
 have E:cubicOverlap L a2 a2 a4=(L^5/2)*(∫x in (0:ℝ)..1,(x-x^2)):=by
   unfold cubicOverlap
   rw [←intervalIntegral.integral_const_mul]
   apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
   intro x hx
   dsimp only
   rw [ground_wave2,ground_wave4]
   unfold AdS5CFT4.Moduli.GlobalKG.volume
   field_simp [(sub_pos.mpr hx.2).ne'] <;>ring
 rw [E,intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop)]
 rw [←show (∫x in (0:ℝ)..1,x^1)=(∫x in (0:ℝ)..1,x) by simp,integral_pow,integral_pow]
 norm_num
 ring

theorem nonzero_extremal_bare(L:ℝ)(hL:0<L):
 frequency a4=frequency a2+frequency a2∧0<cubicOverlap L a2 a2 a4:=by
 rw [actual_extremal_overlap]
 exact ⟨true_extremal_resonance,by positivity⟩

#print axioms actual_extremal_overlap
#print axioms nonzero_extremal_bare
end AdS5CFT4.Protected.GlobalKKResonance
