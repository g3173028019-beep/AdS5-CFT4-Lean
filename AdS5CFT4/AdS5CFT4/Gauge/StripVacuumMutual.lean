import AdS5CFT4.Gauge.StripVacuumRenormalized
/-! Two equal transverse-invariant vacuum strips of width ℓ and
gap d>0. Use the two homologous, noncrossing geometric candidates
(disconnected ℓ,ℓ vs connected d,2ℓ+d), with common regulator
and the independently derived finite area. Under their candidate
selection the mutual information is exactly the positive part of
the finite difference. Classification of unrestricted global RT
surfaces is an external scope condition, not silently assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.StripVacuum
open Real Filter Set
open scoped Topology
def mutualCandidate (L G ℓ d:ℝ):ℝ:=
  2*stripEntropy L G ℓ-min (2*stripEntropy L G ℓ) (stripEntropy L G d+stripEntropy L G (2*ℓ+d))
def entropyCoeff(L G:ℝ):ℝ:=L^3*widthConst^3/G
def gapFactor(ℓ d:ℝ):ℝ:=1/d^2+1/(2*ℓ+d)^2-2/ℓ^2
theorem coeff_pos {L G:ℝ}(lp:0<L)(gp:0<G):0<entropyCoeff L G:=by unfold entropyCoeff;positivity [width_positive]
theorem candidate_exact {L G ℓ d:ℝ}(lp:0<L)(gp:0<G)(wp:0<ℓ)(dp:0<d):
    mutualCandidate L G ℓ d=max 0 (entropyCoeff L G*gapFactor ℓ d):=by
  unfold mutualCandidate
  rw [show 2*stripEntropy L G ℓ-min (2*stripEntropy L G ℓ) (stripEntropy L G d+stripEntropy L G (2*ℓ+d))=
      max 0 (2*stripEntropy L G ℓ-(stripEntropy L G d+stripEntropy L G (2*ℓ+d))) by
        by_cases h:2*stripEntropy L G ℓ≤stripEntropy L G d+stripEntropy L G (2*ℓ+d)
        · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h),sub_self]
        · have k:stripEntropy L G d+stripEntropy L G (2*ℓ+d)≤2*stripEntropy L G ℓ:=le_of_lt (lt_of_not_ge h)
          rw [min_eq_right k,max_eq_right (sub_nonneg.mpr k)]]
  rw [physical_strip_coefficient gp wp,physical_strip_coefficient gp dp,physical_strip_coefficient gp (by positivity)]
  unfold entropyCoeff gapFactor
  congr 1
  field_simp [gp.ne',wp.ne',dp.ne',(show 0<2*ℓ+d by positivity).ne'] <;>ring
theorem actual_gap_factor {ℓ d:ℝ}(wp:0<ℓ)(dp:0<d):
    gapFactor ℓ d=2*(ℓ+d)^2*(3*ℓ^2-(ℓ+d)^2)/(ℓ^2*d^2*(2*ℓ+d)^2):=by
  unfold gapFactor
  field_simp [wp.ne',dp.ne',(show 0<2*ℓ+d by positivity).ne'] <;>ring
theorem gap_sign {ℓ d:ℝ}(wp:0<ℓ)(dp:0<d):
    0<gapFactor ℓ d ↔ d<(sqrt 3-1)*ℓ:=by
  rw [actual_gap_factor wp dp]
  have A:0<2*(ℓ+d)^2:=by positivity
  have B:0<ℓ^2*d^2*(2*ℓ+d)^2:=by positivity
  rw [div_pos_iff_of_pos_right B,mul_pos_iff_of_pos_left A,sub_pos]
  have E:sqrt (3:ℝ)^2=3:=sq_sqrt (by norm_num)
  have P:0<sqrt (3:ℝ)*ℓ:=by positivity
  have W:0<ℓ+d:=by positivity
  rw [←show (sqrt (3:ℝ)*ℓ)^2=3*ℓ^2 by rw [mul_pow,E],sq_lt_sq₀ W.le P.le]
  constructor <;>intro h <;>linarith
theorem mutual_transition {L G ℓ d:ℝ}(lp:0<L)(gp:0<G)(wp:0<ℓ)(dp:0<d):
    0<mutualCandidate L G ℓ d ↔ d<(sqrt 3-1)*ℓ:=by
  rw [candidate_exact lp gp wp dp,lt_max_iff]
  simp only [lt_self_iff_false,false_or]
  rw [mul_pos_iff_of_pos_left (coeff_pos lp gp),gap_sign wp dp]
theorem zero_mutual {L G ℓ d:ℝ}(lp:0<L)(gp:0<G)(wp:0<ℓ)(dp:0<d):
    mutualCandidate L G ℓ d=0 ↔ (sqrt 3-1)*ℓ≤d:=by
  rw [candidate_exact lp gp wp dp]
  constructor
  · intro H
    by_contra K
    have P:=mul_pos (coeff_pos lp gp) ((gap_sign wp dp).mpr (lt_of_not_ge K))
    linarith [le_max_right (0:ℝ) (entropyCoeff L G*gapFactor ℓ d)]
  · intro H
    apply max_eq_left
    exact mul_nonpos_of_nonneg_of_nonpos (coeff_pos lp gp).le (le_of_not_gt (fun P=>not_lt_of_ge H ((gap_sign wp dp).mp P)))
def cutEntropy (L G w ε:ℝ):ℝ:=cutArea L (turningRadius w) ε/(4*G)
theorem common_cutoff_difference {L G ℓ d:ℝ}(lp:0<L)(gp:0<G)(wp:0<ℓ)(dp:0<d):
    Tendsto (fun ε=>2*cutEntropy L G ℓ ε-
      min (2*cutEntropy L G ℓ ε) (cutEntropy L G d ε+cutEntropy L G (2*ℓ+d) ε))
      (𝓝[>] (0:ℝ)) (𝓝 (mutualCandidate L G ℓ d)):=by
  let R:=fun w ε=>renArea L (turningRadius w) ε/(4*G)
  have A(w:ℝ)(h:0<w):Tendsto (R w) (𝓝[>] (0:ℝ)) (𝓝 (stripEntropy L G w)):=by
    rw [physical_strip_coefficient gp h]
    exact actual_strip_entropy_limit lp gp h
  have T:0<2*ℓ+d:=by positivity
  have J:=((A ℓ wp).const_mul 2).sub (((A ℓ wp).const_mul 2).min ((A d dp).add (A (2*ℓ+d) T)))
  apply J.congr
  intro ε
  have K(w:ℝ):cutEntropy L G w ε=R w ε+L^3/ε^2/(4*G):=by unfold cutEntropy R renArea;ring
  simp_rw [K]
  by_cases h:2*R ℓ ε≤R d ε+R (2*ℓ+d) ε
  · rw [min_eq_left h,min_eq_left (by linarith)]
    ring
  · have H:R d ε+R (2*ℓ+d) ε≤2*R ℓ ε:=le_of_lt (lt_of_not_ge h)
    rw [min_eq_right H,min_eq_right (by linarith)]
    ring
#print axioms mutual_transition
#print axioms zero_mutual
#print axioms common_cutoff_difference
end AdS5CFT4.Gauge.StripVacuum
