import AdS5CFT4.Localization.ClassicalMagneticRoot
import AdS5CFT4.Localization.SelectedHermiteIntegral
/-! Genuine phase-invariant complex-shifted integral for the actual
B,C,D Weyl products. No contour shift on a meromorphic integrand and
no identification of electric/magnetic pointwise densities. -/
open Finset Matrix MeasureTheory Complex
open scoped BigOperators ComplexConjugate Matrix
noncomputable section
namespace AdS5CFT4.Localization.ClassicalMagnetic
open SelectedMagnetic OrientifoldHermiteParity
def ν(e N:ℕ):Fin N→ℕ:=fun j↦occupation e j
def shiftedWeight{N:ℕ}(e:ℕ)(B:cartan N)(z:ℂ):ℝ:=
  ∫x,Complex.normSq (A (ν e N) B z x) ∂gaussianCartan N
def translated{N:ℕ}(e:ℕ)(h:cartan N):ℝ:=
  ∫x,SelectedHermiteIntegral.weight (ν e N) (x+h) ∂gaussianCartan N
lemma reflected{N:ℕ}(e:ℕ)(E:e≤1)(B:cartan N)(z:ℂ)(x:cartan N):
    A (ν e N) B (conj z) x=conj (A (ν e N) B z x):=by
  unfold ν
  simp [shifted_root e E,rootCplx,pairC,map_prod,map_mul,map_sub,map_add,map_pow]
lemma positive_pair{N:ℕ}(e:ℕ)(E:e≤1)(B:cartan N)(z:ℂ):
    W (ν e N) B z (conj z)=(shiftedWeight e B z:ℂ):=by
  unfold W shiftedWeight
  rw [←integral_complex_ofReal]
  apply integral_congr_ae;filter_upwards with x
  rw [reflected e E,Complex.mul_conj]
lemma real_A{N:ℕ}(e:ℕ)(E:e≤1)(B:cartan N)(r:ℝ)(x:cartan N):
    A (ν e N) B r x=((OrientifoldHermiteParity.slater e (fun i↦x i+r*B i)).det:ℂ):=by
  unfold ν
  rw [shifted_root e E,actual_slater e E,←actual_pair]
  simp [rootCplx,pairC,pairProduct,Complex.ofReal_prod,Complex.ofReal_pow,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_sub]
lemma real_weight{N:ℕ}(e:ℕ)(E:e≤1)(B:cartan N)(r:ℝ):
    shiftedWeight e B r=translated e (fun i↦r*B i):=by
  unfold shiftedWeight translated
  apply integral_congr_ae;filter_upwards with x
  rw [real_A e E,Complex.normSq_ofReal]
  rw [SelectedHermiteIntegral.weight,pow_two]
  rfl
theorem radial_weight{N:ℕ}(e:ℕ)(E:e≤1)(B:cartan N)(z:ℂ):
    shiftedWeight e B z=translated e (fun i↦‖z‖*B i):=by
  rw [←real_weight e E]
  by_cases hz:z=0
  · simp [hz]
  have nc:(‖z‖:ℂ)≠0:=by exact_mod_cast (norm_pos_iff.2 hz).ne'
  let s:=z/(‖z‖:ℂ)
  let t:=(conj z)/(‖z‖:ℂ)
  have st:s*t=1:=by unfold s t;rw [div_mul_div_comm,Complex.mul_conj'];push_cast;field_simp [nc] <;>ring
  have H:=balanced (ν e N) B (‖z‖:ℂ) (‖z‖:ℂ) s t st
  rw [show s*(‖z‖:ℂ)=z from div_mul_cancel₀ _ nc,
      show t*(‖z‖:ℂ)=conj z from div_mul_cancel₀ _ nc,positive_pair e E] at H
  rw [show W (ν e N) B (‖z‖:ℂ) (‖z‖:ℂ)=(shiftedWeight e B (‖z‖:ℂ):ℂ) by
    simpa using positive_pair e E B (‖z‖:ℂ)] at H
  exact_mod_cast H
#print axioms radial_weight
end AdS5CFT4.Localization.ClassicalMagnetic
