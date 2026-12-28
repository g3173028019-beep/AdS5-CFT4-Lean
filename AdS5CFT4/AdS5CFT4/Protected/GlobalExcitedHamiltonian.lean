import AdS5CFT4.Protected.GlobalExcitedBetaMatrix
import AdS5CFT4.Protected.GlobalExcitedNormalOrder
/-! Actual first-order number-preserving local real g φ⁴/4!
interaction matrix in the two-dimensional SO(4) singlet slice.
Both external pair states are unit measured Gaussian states.
The entire 16-word normal-order contraction has already been
reduced to its six surviving terms. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalQuartic.Excited
open Real Complex MvPolynomial Finset MeasureTheory Matrix
open AdS5CFT4.Moduli.Global (S3 area3 unit3_area)
open scoped Classical Interval ComplexConjugate

def state(i:Fin 2):P6:=if i=0 then AState else BState
def physicalMatrix(L Δ g:ℝ)(i j:Fin 2):ℝ:=
 g/24*(∫x in (0:ℝ)..1,∫s:S3,AdS5CFT4.Moduli.GlobalKG.volume L x*
 (Gaussian.inner (state i) (normalFourth6 (fullModes L Δ x s) (state j))).re ∂area3)

lemma inner_const_real(a b:ℝ):
 (Gaussian.inner (C (a:ℂ):P6) (C (b:ℂ))).re=a*b:=by
 simp [Gaussian.inner]

lemma actual_pair_profile{L Δ x:ℝ}(hL:0<L)(hΔ:2≤Δ)(hx:0≤x)(s:S3)(i:Fin 2):
 pairLower (fullModes L Δ x s) (state i)=C ((groundAmplitude L Δ x*profile Δ i x:ℝ):ℂ):=by
 fin_cases i
 · simpa [state,profile] using (actual_spatial_pair_profiles hL hΔ hx s).1
 · simpa [state,profile] using (actual_spatial_pair_profiles hL hΔ hx s).2.1

lemma matrix_pair_read{L Δ x:ℝ}(hL:0<L)(hΔ:2≤Δ)(hx:0≤x)(s:S3)(i j:Fin 2):
 (Gaussian.inner (state i) (normalFourth6 (fullModes L Δ x s) (state j))).re=
  6*(groundAmplitude L Δ x)^2*profile Δ i x*profile Δ j x:=by
 rw [actual_normalFourth6 _ _ _
   ⟨_,actual_pair_profile hL hΔ hx s i⟩ ⟨_,actual_pair_profile hL hΔ hx s j⟩,
   actual_pair_profile hL hΔ hx s i,actual_pair_profile hL hΔ hx s j]
 have H:(6:ℂ)=((6:ℝ):ℂ):=by norm_cast
 rw [H,Complex.re_ofReal_mul,inner_const_real]
 ring

lemma matrix_integrand{L Δ x:ℝ}(hL:0<L)(hΔ:2≤Δ)(hx:0<x)(h1:x<1)(s:S3)(i j:Fin 2):
 AdS5CFT4.Moduli.GlobalKG.volume L x*
 (Gaussian.inner (state i) (normalFourth6 (fullModes L Δ x s) (state j))).re=
 12*((L^5/2)*(normFactor L Δ)^2)*(density Δ x*profile Δ i x*profile Δ j x):=by
 rw [matrix_pair_read hL hΔ hx.le]
 unfold groundAmplitude v0
 have H:(sqrt 2*(normalizedMode L Δ x)^2)^2=2*(normalizedMode L Δ x)^4:=by
   rw [mul_pow,sq_sqrt (by norm_num)]
   ring
 rw [H]
 calc _=12*(AdS5CFT4.Moduli.GlobalKG.volume L x*normalizedMode L Δ x^4)*profile Δ i x*profile Δ j x:=by ring
      _=_:=by rw [true_quartic_integrand hL hΔ hx h1];unfold density;ring

theorem original_matrix_reduce{L Δ:ℝ}(hL:0<L)(hΔ:2≤Δ)(g:ℝ)(i j:Fin 2):
 physicalMatrix L Δ g i j=
 g/2*(area3.real Set.univ)*((L^5/2)*(normFactor L Δ)^2)*radialMatrix Δ i j:=by
 have E:(∫x in (0:ℝ)..1,∫s:S3,AdS5CFT4.Moduli.GlobalKG.volume L x*
 (Gaussian.inner (state i) (normalFourth6 (fullModes L Δ x s) (state j))).re ∂area3)=
 (12*((L^5/2)*(normFactor L Δ)^2)*area3.real Set.univ)*radialMatrix Δ i j:=by
  unfold radialMatrix
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro x hx
  simp_rw [matrix_integrand hL hΔ hx.1 hx.2]
  rw [integral_const]
  simp [smul_eq_mul]
  ring
 unfold physicalMatrix
 rw [E]
 ring

def shapeMatrix(Δ:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
 !![(3*Δ+1)/(2*Δ+1),sqrt (Δ*(Δ-1))/(2*Δ+1);
    sqrt (Δ*(Δ-1))/(2*Δ+1),3*Δ/(2*Δ+1)]

lemma actual_entry{Δ:ℝ}(hΔ:2≤Δ)(i j:Fin 2):
 radialMatrix Δ i j=moment Δ 0*shapeMatrix Δ i j:=by
 fin_cases i <;>fin_cases j
 · exact radial_matrix_AA hΔ
 · exact radial_matrix_AB hΔ
 · exact radial_matrix_BA hΔ
 · exact radial_matrix_BB hΔ

theorem actual_excited_hamiltonian{L Δ:ℝ}(hL:0<L)(hΔ:2≤Δ)(g:ℝ):
 physicalMatrix L Δ g=(energyRead L Δ g 2)•shapeMatrix Δ:=by
 ext i j
 rw [original_matrix_reduce hL hΔ,actual_entry hΔ,Matrix.smul_apply,smul_eq_mul,
   (physical_energy_shift hL hΔ g).2.2,moment0 hΔ,actual_norm_factor hL hΔ,unit3_area]
 field_simp [hL.ne',pi_ne_zero,show 2*Δ-2≠0 by linarith,show 2*Δ-1≠0 by linarith]
 ring

#print axioms original_matrix_reduce
#print axioms actual_excited_hamiltonian
end AdS5CFT4.Protected.GlobalQuartic.Excited
