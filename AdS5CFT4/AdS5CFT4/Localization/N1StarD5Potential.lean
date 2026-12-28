import AdS5CFT4.Localization.N1StarVacuum
import AdS5CFT4.Moduli.Potential
/-! # Selected dielectric potential, exact gauge finite-rank coefficient
Use the literal N=1* F/D matrices on the ansatz Φ_i=(2/k)φ J_i.
The full classical physical potential obtains an exact 1−1/k²
factor relative to the large-magnetic-flux D5 probe potential in
Polchinski–Strassler Eq.72 (M=1, ζ=−3√2). The latter is supplied
as the *leading* probe action including the G3 cubic source and
the SUSY-normalized quadratic mass term, not identified with the
full nonlinear IIB solution. Its DBI quartic and magnetic charge
are independently derived in N1StarD5Flux.
-/
noncomputable section
open Matrix Finset Real Complex Filter
open scoped ComplexConjugate Topology
namespace AdS5CFT4.Localization.N1StarD5Potential
open RankJumpNahm
def scale{k:ℕ}(a:ℂ)(T:RankJumpNahm.M k):RankJumpNahm.M k:=a • T
theorem scaled_F{k:ℕ}(c a:ℂ){T U V:RankJumpNahm.M k}(H:RankJumpNahm.comm U V=Complex.I • T):
    N1StarPotential.F c (scale a T) (scale a U) (scale a V)=(Complex.I*a^2+c*a) • T:=by
  unfold N1StarPotential.F BetaSuperpotential.comm scale
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,←smul_sub]
  rw [←RankJumpNahm.comm,H,smul_smul,←add_smul]
  congr 1;ring
theorem scaled_D{k:ℕ}(a:ℂ){T:RankJumpNahm.M k}(H:T.IsHermitian):
    BetaSuperpotential.comm (scale a T) (scale a T)ᴴ=0:=by
  unfold scale BetaSuperpotential.comm
  rw [conjTranspose_smul,H.eq]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [mul_comm (star a),sub_self]
theorem norm_trace{k:ℕ}(A:RankJumpNahm.M k):
    (BetaSuperpotential.norm2 A:ℂ)=trace (Aᴴ*A):=by
  rw [Moduli.trace_adjoint_mul_self]
  congr 1
  unfold BetaSuperpotential.norm2 Moduli.frobeniusSq
  rw [Finset.sum_comm]
theorem norm_scale{k:ℕ}(c:ℂ)(A:RankJumpNahm.M k):
    BetaSuperpotential.norm2 (c • A)=Complex.normSq c*BetaSuperpotential.norm2 A:=by
  unfold BetaSuperpotential.norm2
  simp_rw [Matrix.smul_apply,smul_eq_mul,Complex.normSq_mul,←mul_sum]
theorem spin_norm(k:ℕ):BetaSuperpotential.norm2 (X k)+BetaSuperpotential.norm2 (Y k)+BetaSuperpotential.norm2 (Z k)=
    (k:ℝ)*((k:ℝ)^2-1)/4:=by
  apply Complex.ofReal_injective
  push_cast
  rw [norm_trace,norm_trace,norm_trace,(hermitianX k).eq,(hermitianY k).eq,(hermitianZ k).eq,←trace_add,←trace_add,casimir,trace_smul,trace_one]
  simp;ring
theorem literal_FD_energy(k:ℕ)(c a:ℂ):
    N1StarPotential.energy c (scale a (X k)) (scale a (Y k)) (scale a (Z k))=
    Complex.normSq (Complex.I*a^2+c*a)*(k:ℝ)*((k:ℝ)^2-1)/4:=by
  unfold N1StarPotential.energy
  rw [scaled_F c a YZ,scaled_F c a ZX,scaled_F c a XY]
  simp only [BetaSuperpotential.D,scaled_D a (hermitianX k),scaled_D a (hermitianY k),scaled_D a (hermitianZ k),add_zero]
  have H:BetaSuperpotential.norm2 (0:RankJumpNahm.M k)=0:=(BetaSuperpotential.norm_zero _).mpr rfl
  rw [H,add_zero]
  simp_rw [norm_scale,←mul_add]
  rw [spin_norm];ring
def chiralMass(m:ℝ):ℂ:=(m/Real.sqrt 2:ℝ)
def source(k:ℕ)(φ:ℂ):ℂ:=2*φ/(k:ℂ)
def Fpolynomial(k:ℕ)(m:ℝ)(φ:ℂ):ℂ:=φ^2-Complex.I*(chiralMass m)*(k:ℂ)/2*φ
def leadingD5(k:ℕ)(m g:ℝ)(φ:ℂ):ℝ:=4/(Real.pi*g*k)*Complex.normSq (Fpolynomial k m φ)
/-- Kähler coefficient 2/gYM², W factor 2√2/gYM²,
gYM²=4πg from the primary convention; hence full F potential factor
4/gYM²=1/(πg). -/
def gaugeEnergy(k:ℕ)(m g:ℝ)(φ:ℂ):ℝ:=
  1/(Real.pi*g)*N1StarPotential.energy (chiralMass m)
    (scale (source k φ) (X k)) (scale (source k φ) (Y k)) (scale (source k φ) (Z k))
theorem actual_polynomial{ k:ℕ}(K:0<k)(m:ℝ)(φ:ℂ):
    Complex.I*(source k φ)^2+(chiralMass m)*(source k φ)=
      (4*Complex.I/(k:ℂ)^2)*Fpolynomial k m φ:=by
  unfold source Fpolynomial
  field_simp [show (k:ℂ)≠0 by exact_mod_cast K.ne']
  ring_nf
  rw [Complex.I_sq];ring
theorem exact_ratio{k:ℕ}(K:0<k)(m g:ℝ)(φ:ℂ):
    gaugeEnergy k m g φ=(1-1/(k:ℝ)^2)*leadingD5 k m g φ:=by
  unfold gaugeEnergy leadingD5
  rw [literal_FD_energy,actual_polynomial K,Complex.normSq_mul]
  have H:Complex.normSq (4*Complex.I/(k:ℂ)^2)=16/(k:ℝ)^4:=by
    simp [Complex.normSq_div,Complex.normSq_mul,map_pow,Complex.normSq_natCast]
    ring
  rw [H]
  by_cases G:g=0
  · simp [G]
  · field_simp [show (k:ℝ)≠0 by exact_mod_cast K.ne',Real.pi_ne_zero,G]
    <;>ring
def bulkVacuum(k:ℕ)(m:ℝ):ℂ:=Complex.I*chiralMass m*(k:ℂ)/2
theorem positive_minima{k:ℕ}(K:0<k)(m:ℝ){g:ℝ}(G:0<g)(φ:ℂ):
    leadingD5 k m g φ=0↔φ=0∨φ=bulkVacuum k m:=by
  unfold leadingD5
  have P:0<(4:ℝ)/(Real.pi*g*k):=by positivity
  rw [mul_eq_zero,or_iff_right P.ne',Complex.normSq_eq_zero,Fpolynomial,bulkVacuum]
  rw [show φ^2-Complex.I*chiralMass m*(k:ℂ)/2*φ=φ*(φ-Complex.I*chiralMass m*(k:ℂ)/2) by ring,mul_eq_zero,sub_eq_zero]
/-- Eq.2 of the primary paper: complex coordinates z=(x+iy)/√2.
The real radius is therefore √2 |z|=2√2 πα'|φ|. -/
def realRadius(α:ℝ)(φ:ℂ):ℝ:=2*Real.sqrt 2*Real.pi*α*‖φ‖
theorem bulk_radius(k:ℕ){α m:ℝ}(A:0≤α):
    realRadius α (bulkVacuum k m)=Real.pi*α*|m| * k:=by
  unfold realRadius bulkVacuum chiralMass
  simp [norm_div,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_nonneg (sqrt_nonneg _)]
  have H:Real.sqrt (2:ℝ)≠0:=by positivity
  field_simp [H]
  <;>ring
theorem radius_ratio_limit{α m:ℝ}(A:0<α)(M:m≠0):
    Tendsto (fun k:ℝ↦Real.sqrt ((k^2-1)/k^2)) atTop (𝓝 1):=by
  have H: Tendsto (fun k:ℝ↦1-k⁻¹^2) atTop (𝓝 (1:ℝ)):=by
    simpa using ((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2).const_sub 1
  have S:=continuous_sqrt.continuousAt.tendsto.comp H
  rw [Real.sqrt_one] at S
  apply S.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with k K
  simp only [Function.comp_def]
  congr 1;field_simp [K.ne'] <;> ring

#print axioms literal_FD_energy
#print axioms exact_ratio
#print axioms positive_minima
#print axioms bulk_radius
#print axioms radius_ratio_limit
end AdS5CFT4.Localization.N1StarD5Potential
