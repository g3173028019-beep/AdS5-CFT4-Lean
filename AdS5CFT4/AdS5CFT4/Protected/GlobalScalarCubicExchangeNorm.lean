import AdS5CFT4.Protected.GlobalScalarCubicExchangeRadial
/-! Actual canonical KG normalization and ordinary invariant
global-time Hamiltonian volume, including the true S³ angular
factor for the constant mode. The intermediate radial modes are
unit norm independently of their selected vanishing couplings. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalCubicExchange
open Real MeasureTheory AdS5CFT4.Moduli.GlobalKG
open AdS5CFT4.Moduli.Global (area3 unit3_area)
open AdS5CFT4.Protected.GlobalKKResonance
open AdS5CFT4.Protected.GlobalQuartic (normFactor actual_norm_factor normalizedMode)
open scoped Interval

def recFactor(L Δ:ℝ)(n:ℕ):ℝ:=(area3.real Set.univ*measuredKGnorm L (2*Δ-2) 0 n)⁻¹

lemma rec_positive{L Δ:ℝ}(hL:0<L)(hΔ:3≤Δ)(n:ℕ):0<recFactor L Δ n:=by
 unfold recFactor
 rw [unit3_area]
 exact inv_pos.mpr (mul_pos (by positivity) (positive_measured_KGnorm hL (by linarith:2≤2*Δ-2) 0 n).2)

def receivingNormalized(L Δ:ℝ)(n:ℕ)(x:ℝ):ℝ:=sqrt (recFactor L Δ n)*mode (2*Δ-2) 0 n x

theorem actual_receiving_norm{L Δ:ℝ}(hL:0<L)(hΔ:3≤Δ)(n:ℕ):
 (sqrt (recFactor L Δ n))^2*area3.real Set.univ*measuredKGnorm L (2*Δ-2) 0 n=1:=by
 rw [sq_sqrt (rec_positive hL hΔ n).le,recFactor,mul_assoc]
 have H:0<area3.real Set.univ*measuredKGnorm L (2*Δ-2) 0 n:=by
   rw [unit3_area]
   exact mul_pos (by positivity) (positive_measured_KGnorm hL (by linarith:2≤2*Δ-2) 0 n).2
 exact inv_mul_cancel₀ H.ne'

def normOverlap(L Δ:ℝ)(hΔ:3≤Δ)(n:ℕ):ℝ:=
 area3.real Set.univ*normFactor L Δ*sqrt (recFactor L Δ n)*bareOverlap L Δ hΔ n

theorem true_normalized_overlap{L Δ:ℝ}(hL:0<L)(hΔ:3≤Δ)(n:ℕ):
 area3.real Set.univ*(∫x in (0:ℝ)..1,AdS5CFT4.Moduli.GlobalKG.volume L x*
   normalizedMode L Δ x^2*receivingNormalized L Δ n x)=normOverlap L Δ hΔ n:=by
 have P:0<normFactor L Δ:=by
  rw [actual_norm_factor hL (by linarith:2≤Δ)]
  positivity [show 0<Δ-1 by linarith]
 unfold normOverlap bareOverlap cubicOverlap
 rw [show area3.real Set.univ*normFactor L Δ*sqrt (recFactor L Δ n)=
   area3.real Set.univ*(normFactor L Δ*sqrt (recFactor L Δ n)) by ring,mul_assoc]
 congr 1
 rw [←intervalIntegral.integral_const_mul]
 apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
 intro x _
 simp only [normalizedMode,receivingNormalized,wave,incoming,receiving,ground]
 rw [mul_pow,sq_sqrt P.le]
 ring

theorem normalized_excited_zero(L Δ:ℝ)(hΔ:3≤Δ)(n:ℕ)(hn:0<n):normOverlap L Δ hΔ n=0:=by
 rw [normOverlap,all_excited_zero L Δ hΔ n hn,mul_zero]

theorem normOverlap_sq_ground{L Δ:ℝ}(hL:0<L)(hΔ:3≤Δ):
 normOverlap L Δ hΔ 0^2=L/(32*π^2*(2*Δ-3)):=by
 unfold normOverlap
 simp only [mul_pow]
 rw [sq_sqrt (rec_positive hL hΔ 0).le,show recFactor L Δ 0=normFactor L (2*Δ-2) by rfl,
   actual_norm_factor hL (by linarith:2≤Δ),actual_norm_factor hL (by linarith:2≤2*Δ-2),
   actual_ground_overlap,unit3_area]
 field_simp [hL.ne',pi_ne_zero,show 2*Δ-3≠0 by linarith,show 2*Δ-2≠0 by linarith,show Δ-1≠0 by linarith,show -1+Δ≠0 by linarith]
 <;>ring

#print axioms actual_receiving_norm
#print axioms true_normalized_overlap
#print axioms normOverlap_sq_ground
end AdS5CFT4.Protected.GlobalCubicExchange
