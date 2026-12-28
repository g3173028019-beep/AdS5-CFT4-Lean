import AdS5CFT4.Perturbative.S4MirrorUniformBound
import Mathlib.Analysis.PSeries
/-! # Absolute summability of the actual S=4 mirror real integrals
The previously checked kernel is bounded by an integrable Lorentzian
times Q^-12, uniformly for Q≥8. The finitely many remaining bound states
are absolutely integrable from the removed-pole analysis. No dynamical
residue identity is assumed in this global real-axis result. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Complex Real MeasureTheory Filter

theorem rational_lorentzian {Q q:ℝ}(H:8≤Q):
    ‖rationalKernel Q q‖≤((2:ℝ)^58/Q^12)*(1+q^2)⁻¹:=by
  have Q0:0<Q:=by linarith
  have Q14:Q^14≤(q^2+Q^2)^7:=by
    have E:=pow_le_pow_left₀ (sq_nonneg Q) (by nlinarith [sq_nonneg q]:Q^2≤q^2+Q^2) 7
    simpa only [←pow_mul] using E
  have L:1+q^2≤q^2+Q^2:=by nlinarith [sq_nonneg (Q-8)]
  have Den:Q^14*(1+q^2)≤(q^2+Q^2)^8:=by
    rw [show (q^2+Q^2)^8=(q^2+Q^2)^7*(q^2+Q^2) by ring]
    exact mul_le_mul Q14 L (by positivity) (by positivity)
  calc
    _≤(2:ℝ)^58*Q^2/(q^2+Q^2)^8:=rational_real_bound H
    _≤(2:ℝ)^58*Q^2/(Q^14*(1+q^2)):=div_le_div_of_nonneg_left (by positivity) (by positivity) Den
    _=_:=by field_simp [Q0.ne'] <;>ring

theorem filled_lorentzian {Q:ℕ}(H:8≤Q)(q:ℝ):
    ‖filled Q q‖≤((2:ℝ)^58/(Q:ℝ)^12)*(1+q^2)⁻¹:=by
  have N:Q≠1:=by omega
  simpa [filled,N] using rational_lorentzian (Q:=(Q:ℝ)) (q:=q) (by exact_mod_cast H)

def absMirrorIntegral(Q:ℕ):ℝ:=∫q:ℝ,‖rawKernel Q q‖
def lorentzianMass:ℝ:=∫q:ℝ,(1+q^2)⁻¹

theorem absMirrorIntegral_nonneg(Q:ℕ):0≤absMirrorIntegral Q:=integral_nonneg (fun _=>norm_nonneg _)

theorem absMirrorIntegral_bound {Q:ℕ}(H:8≤Q):
    absMirrorIntegral Q≤(2:ℝ)^58*lorentzianMass/(Q:ℝ)^12:=by
  have H0:0<Q:=by omega
  have E:(fun q:ℝ=>‖rawKernel Q q‖)=ᵐ[volume](fun q:ℝ=>‖filled Q q‖):=by
    filter_upwards [raw_eq_filled_ae H0] with q E
    exact congrArg norm E
  unfold absMirrorIntegral lorentzianMass
  rw [integral_congr_ae E]
  let m:ℝ:=(2:ℝ)^58/(Q:ℝ)^12
  have A:=integral_mono (filled_integrable H0).norm
    (integrable_inv_one_add_sq.const_mul m) (fun q=>filled_lorentzian H q)
  rw [integral_const_mul] at A
  exact A.trans_eq (by dsimp [m];ring)

theorem absolute_tower_summable:Summable (fun n:ℕ=>absMirrorIntegral (n+1)):=by
  apply (summable_nat_add_iff 7).mp
  have S:Summable (fun n:ℕ=>1/((n+8:ℕ):ℝ)^12):=
    (summable_nat_add_iff 8).2 (Real.summable_one_div_nat_pow.mpr (by decide))
  have U:=S.mul_left ((2:ℝ)^58*lorentzianMass)
  apply Summable.of_nonneg_of_le (fun n=>absMirrorIntegral_nonneg ((n+7)+1)) _ U
  intro n
  have E:((n+7)+1:ℕ)=n+8:=by omega
  rw [E]
  have A:=absMirrorIntegral_bound (Q:=n+8) (by omega)
  simpa only [div_eq_mul_inv,one_mul] using A

theorem mirror_tower_summable:Summable (fun n:ℕ=>∫q:ℝ,rawKernel (n+1) q):=
  absolute_tower_summable.of_norm_bounded (fun n=>norm_integral_le_integral_norm _)

end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.absMirrorIntegral_bound
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.absolute_tower_summable
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.mirror_tower_summable
