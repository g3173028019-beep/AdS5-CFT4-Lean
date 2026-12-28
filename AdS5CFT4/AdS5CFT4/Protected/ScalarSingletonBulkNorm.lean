import AdS5CFT4.Protected.ScalarSingletonCenter
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Distinguishing the boundary dimension-one singleton from an
ordinary normalizable scalar field in standard Lorentzian AdS₅.
For the Poincaré time slice, induced four-dimensional spatial
metric determinant and future unit normal are used in the actual
Klein-Gordon current. Selected positive-frequency pure radial
power is a near-boundary profile, not a claim of a globally
normalizable mode for arbitrary frequency/momentum.
No renormalized alternate-quantization boundary norm is assumed. -/
noncomputable section
namespace AdS5CFT4.Protected.ScalarKL
open MeasureTheory Set Matrix Real Complex Filter
open scoped BigOperators ComplexConjugate Topology
def spatialMetric(L z:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=Matrix.diagonal (fun _=>L^2/z^2)
lemma spatialDet(L z:ℝ):(spatialMetric L z).det=(L/z)^8:=by
  unfold spatialMetric
  rw [Matrix.det_diagonal]
  simp [Finset.prod_const,Fintype.card_fin]
  ring
def sliceVolume(L z:ℝ):ℝ:=Real.sqrt (spatialMetric L z).det
lemma volume_read(L z:ℝ):sliceVolume L z=(L/z)^4:=by
  unfold sliceVolume;rw [spatialDet,show (L/z)^8=((L/z)^4)^2 by ring,Real.sqrt_sq (by positivity)]
def unitTimeNormal(L z:ℝ):ℝ:=z/L
lemma normal_norm(L z:ℝ)(hL:0<L)(hz:0<z):
    (-(L^2/z^2))*unitTimeNormal L z^2= -1:=by
  unfold unitTimeNormal
  field_simp [hL.ne',hz.ne']
def seed(Δ z ω t:ℝ):ℂ:=(z^Δ:ℝ)*Complex.exp (-Complex.I*(ω:ℂ)*(t:ℂ))
lemma phase_deriv(Δ z ω t:ℝ):
    HasDerivAt (seed Δ z ω) (-Complex.I*(ω:ℂ)*seed Δ z ω t) t:=by
  have E:=(((hasDerivAt_id' t).ofReal_comp).const_mul (-Complex.I*(ω:ℂ))).cexp
  have F:=E.const_mul ((z^Δ:ℝ):ℂ)
  convert F using 1
  · rfl
  · unfold seed;norm_num;ring
lemma seed_norm(Δ z ω t:ℝ)(hz:0<z):‖seed Δ z ω t‖=z^Δ:=by
  unfold seed
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg hz.le _),Complex.norm_exp]
  have E:(-Complex.I*(ω:ℂ)*(t:ℂ)).re=0:=by simp [Complex.mul_re,Complex.I_im,Complex.I_re]
  rw [E,Real.exp_zero,mul_one]
def timeCurrent(Δ z ω t:ℝ):ℂ:=
  Complex.I*(conj (seed Δ z ω t)*deriv (seed Δ z ω) t-
     seed Δ z ω t*conj (deriv (seed Δ z ω) t))
theorem actual_current(Δ z ω t:ℝ)(hz:0<z):
    timeCurrent Δ z ω t=(2*ω*z^(2*Δ):ℝ):=by
  unfold timeCurrent
  rw [(phase_deriv Δ z ω t).deriv]
  simp only [map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal,neg_neg]
  have E:conj (seed Δ z ω t)*seed Δ z ω t=((‖seed Δ z ω t‖^2:ℝ):ℂ):=by
    rw [mul_comm,Complex.mul_conj'];push_cast;rfl
  rw [seed_norm Δ z ω t hz] at E
  have H:z^Δ*z^Δ=z^(2*Δ):=by rw [←Real.rpow_add hz];congr 1;ring
  calc _=2*(ω:ℂ)*(conj (seed Δ z ω t)*seed Δ z ω t):=by
          linear_combination (-2*(ω:ℂ)*(conj (seed Δ z ω t)*seed Δ z ω t))*Complex.I_mul_I
       _=_:=by rw [E,pow_two,H];push_cast;rfl
def sliceNorm(L Δ z ω t:ℝ):ℝ:=sliceVolume L z*unitTimeNormal L z*(timeCurrent Δ z ω t).re
theorem true_slice_norm(L Δ z ω t:ℝ)(hL:0<L)(hz:0<z):
    sliceNorm L Δ z ω t=2*ω*L^3*z^(2*Δ-3):=by
  unfold sliceNorm unitTimeNormal
  rw [volume_read,actual_current Δ z ω t hz,Complex.ofReal_re]
  have H:z^(2*Δ-3)*z^(3:ℝ)=z^(2*Δ):=by rw [←Real.rpow_add hz];congr 1;ring
  norm_num at H
  have E:z^(2*Δ)/z^3=z^(2*Δ-3):=(div_eq_iff (pow_ne_zero _ hz.ne')).2 H.symm
  rw [←E]
  field_simp [hL.ne',hz.ne'] <;>ring
/-- The standard positive bulk KG norm near z=0 is finite exactly
for Δ>1 when ω,L>0. A genuine Δ=1 profile is not a normalizable
ordinary propagating mode with this unrenormalized inner product. -/
theorem norm_integrable_iff(L Δ ω t R:ℝ)(hL:0<L)(hω:0<ω)(hR:0<R):
    IntegrableOn (fun z=>sliceNorm L Δ z ω t) (Ioo 0 R)↔1<Δ:=by
  have E:(fun z=>sliceNorm L Δ z ω t)=ᶠ[ae (volume.restrict (Ioo 0 R))] (fun z=>2*ω*L^3*z^(2*Δ-3)):=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with z hz
    exact true_slice_norm L Δ z ω t hL hz.1
  have C:2*ω*L^3≠0:=by positivity
  constructor
  · intro I
    have J:IntegrableOn (fun z=>z^(2*Δ-3)) (Ioo 0 R):=by
      refine ((I.congr E).const_mul (2*ω*L^3)⁻¹).congr ?_
      exact Filter.Eventually.of_forall (fun z=>by change (2*ω*L^3)⁻¹*(2*ω*L^3*z^(2*Δ-3))=z^(2*Δ-3);rw [←mul_assoc,inv_mul_cancel₀ C,one_mul])
    have V: -1<2*Δ-3:=(intervalIntegral.integrableOn_Ioo_rpow_iff hR).mp J
    linarith
  · intro h
    exact (((intervalIntegral.integrableOn_Ioo_rpow_iff hR).mpr (by linarith : -1<2*Δ-3)).const_mul (2*ω*L^3)).congr E.symm
theorem singleton_cutoff_log(L ω t ε R:ℝ)(hL:0<L)(hε:0<ε)(hR:0<R):
    (∫z in ε..R,sliceNorm L 1 z ω t)=2*ω*L^3*Real.log (R/ε):=by
  have H:(∫z in ε..R,sliceNorm L 1 z ω t)=∫z in ε..R,2*ω*L^3*z⁻¹:=by
    apply intervalIntegral.integral_congr
    intro z hz
    have h:0<z:=lt_of_lt_of_le (lt_min hε hR) hz.1
    change sliceNorm L 1 z ω t=_
    rw [true_slice_norm L 1 z ω t hL h]
    norm_num [Real.rpow_neg_one]
  rw [H,intervalIntegral.integral_const_mul,integral_inv_of_pos hε hR]
#print axioms true_slice_norm
#print axioms norm_integrable_iff
#print axioms singleton_cutoff_log
end AdS5CFT4.Protected.ScalarKL
