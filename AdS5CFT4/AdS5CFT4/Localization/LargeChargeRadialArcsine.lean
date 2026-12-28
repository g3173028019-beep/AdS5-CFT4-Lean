import AdS5CFT4.Localization.LargeChargeRadialLimit
import AdS5CFT4.Localization.LatitudeCylinderAngular
/-! The exact limiting three-step walk has an independent real
angular realization. Its diagonal is the moment of 2+2 cos θ
under the normalized true circle, i.e. the arcsine law on [0,4].
We do not identify the large charge measure by an assumed saddle.
-/
noncomputable section
open Complex Real MeasureTheory Finset Filter
open scoped Classical Topology ComplexConjugate
namespace AdS5CFT4.Localization.LargeChargeRadial
open LatitudeCylinder SchurGas
def shifted(x:ℝ):ℂ:=2+wave x
lemma shifted_norm(x:ℝ):‖shifted x‖≤4:=by
  unfold shifted
  exact (norm_add_le _ _).trans (by norm_num;linarith [wave_norm x])
lemma shifted_integrable(p:ℕ)(d:ℤ):
    Integrable (fun x↦shifted x^p*char (-d) x) circle:=by
  apply Integrable.mono' (integrable_const ((4:ℝ)^p)) (show Continuous _ by unfold shifted;fun_prop).aestronglyMeasurable
  exact Eventually.of_forall (fun x↦by rw [norm_mul,norm_pow,char_norm,mul_one];exact pow_le_pow_left₀ (norm_nonneg _) (shifted_norm x) _)
theorem angular_moment(p:ℕ)(d:ℤ):
    (∫x,shifted x^p*char (-d) x ∂circle)=(walk p d:ℂ):=by
  induction p generalizing d with
  | zero=>
    simp only [pow_zero,one_mul,char_integral,walk]
    by_cases D:d=0 <;> simp [D]
  | succ p ih=>
    have E(x:ℝ):shifted x^(p+1)*char (-d) x=
        shifted x^p*char (-(d-1)) x+2*(shifted x^p*char (-d) x)+shifted x^p*char (-(d+1)) x:=by
      rw [pow_succ,show shifted x=2+char 1 x+char (-1) x by unfold shifted wave;ring]
      rw [show -(d-1)=1+(-d) by ring,show -(d+1)=(-1)+(-d) by ring,char_add,char_add]
      ring
    simp_rw [E]
    have J:Integrable (fun x:ℝ↦shifted x^p*char (-(d-1)) x+2*(shifted x^p*char (-d) x)) circle:=(shifted_integrable p (d-1)).add ((shifted_integrable p d).const_mul 2)
    rw [integral_add J (shifted_integrable p (d+1))]
    rw [integral_add (shifted_integrable p (d-1)) ((shifted_integrable p d).const_mul 2),integral_const_mul,ih,ih,ih,walk]
    push_cast;rfl
lemma shifted_real(x:ℝ):shifted x=((2+2*Real.cos (2*Real.pi*x):ℝ):ℂ):=by
  unfold shifted wave char
  rw [show ((1:ℤ):ℂ)*(2*(Real.pi:ℂ)*I)*(x:ℂ)=((2*Real.pi*x:ℝ):ℂ)*I by push_cast;ring,
      show ((-1:ℤ):ℂ)*(2*(Real.pi:ℂ)*I)*(x:ℂ)=((- (2*Real.pi*x):ℝ):ℂ)*I by push_cast;ring]
  rw [Complex.exp_mul_I,Complex.exp_mul_I]
  push_cast
  simp [Complex.ofReal_cos,Complex.ofReal_sin]
  ring
theorem true_arcsine_moment(p:ℕ):
    (∫x, (2+2*Real.cos (2*Real.pi*x))^p ∂circle)=walk p 0:=by
  have H:=angular_moment p 0
  simp_rw [show -(0:ℤ)=0 by norm_num,char_zero,mul_one,shifted_real,←Complex.ofReal_pow] at H
  have K:(∫x,(((2+2*Real.cos (2*Real.pi*x))^p:ℝ):ℂ) ∂circle)=
      ((∫x,(2+2*Real.cos (2*Real.pi*x))^p ∂circle:ℝ):ℂ):=integral_ofReal
  rw [K] at H
  exact_mod_cast H
open TTStarRadialMeasure TTStarLaguerreTower TTStarHankel MassLocal
theorem true_fixed_rank_arcsine{N:ℕ}(N2:1<N)(p:ℕ):
    Tendsto (fun j:ℕ↦Rread N2 ((Polynomial.C ((j:ℝ)⁻¹)*Polynomial.X)^p*(Lp N j)^2)/
      h (shape N) j) atTop (𝓝 (∫x,(2+2*Real.cos (2*Real.pi*x))^p ∂circle)):=by
  rw [true_arcsine_moment];exact radial_moment_limit N2 p
#print axioms true_fixed_rank_arcsine
end AdS5CFT4.Localization.LargeChargeRadial
