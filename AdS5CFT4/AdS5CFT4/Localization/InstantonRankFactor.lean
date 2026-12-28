import AdS5CFT4.Localization.InstantonChiSphere
import Mathlib.Analysis.SpecialFunctions.Stirling
/-! # Exact finite-rank normalization of the one-instanton, and its √N limit
At fixed gauge coupling the rank-dependent angular and radial integrals
must be combined with the supplied (N−1)!(N−2)! group-orbit Jacobian.
The relative coefficient is normalized to the genuine SU(2) integral. -/
open Real Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.InstantonRankFactor
open AdS5CFT4.Moduli InstantonChiSphere InstantonChiRadial
def coeff (n:ℕ) (ρ:ℝ):=ρ^(4*n+1)*cartesian n ρ (fun _ ↦1) (fun _ ↦1)/
   (((n+1).factorial:ℝ)*n.factorial)
def ratio (m:ℕ):ℝ:=2*m*(2*m).factorial/(4^m*(m.factorial:ℝ)^2)
theorem value {ρ:ℝ} (h:0<ρ) (n:ℕ) :
    coeff n ρ=(2*n+2).factorial*π^3/(2^(2*n+4)*ρ^5*((n+1).factorial:ℝ)*n.factorial) := by
  unfold coeff;rw [factorized h];simp [fiveSphere_area];ring
theorem exact_rank {ρ:ℝ} (h:0<ρ) (n:ℕ) : coeff n ρ/coeff 0 ρ=ratio (n+1) := by
  rw [value h,value h];norm_num [ratio]
  rw [show 2*(n+1)=2*n+2 by omega,Nat.factorial_succ]
  push_cast
  have P:(2:ℝ)^(2*n+4)=16*4^n := by rw [pow_add,pow_mul];norm_num;ring
  rw [P,pow_succ (4:ℝ)];field_simp (disch:=positivity) <;>ring_nf
  rw [show 1+n=n+1 by omega,Nat.factorial_succ];push_cast;ring
private theorem square {m:ℕ} (h:0<m) : (ratio m/√(m:ℝ))^2=
    (4*((m:ℝ)/(2*m+1)))/Wallis.W m := by
  have P:((4:ℝ)^m)^2=2^(4*m) := by rw [show (4:ℝ)=2^2 by norm_num,←pow_mul,←pow_mul];congr 1;omega
  have h0:0<(m:ℝ):=by exact_mod_cast h
  simp only [ratio,div_pow,sq_sqrt h0.le,mul_pow,P,Wallis.W_eq_factorial_ratio]
  field_simp (disch:=positivity) <;>ring
theorem coefficient_large : Tendsto (fun m:ℕ ↦ratio m/√(m:ℝ)) atTop (𝓝 (2/√π)) := by
  have H:=(Stirling.tendsto_self_div_two_mul_self_add_one.const_mul 4).div Wallis.tendsto_W_nhds_pi_div_two
    (show π/2≠0 by positivity)
  have H':=H.sqrt
  have C : √(4*(1/2)/(π/2))=2/√π := by
    rw [show (4*(1/2)/(π/2):ℝ)=4/π by ring,Real.sqrt_div (by norm_num)];norm_num
  rw [C] at H';apply H'.congr';filter_upwards [eventually_gt_atTop 0] with m hm
  change √(4*(m/(2*(m:ℝ)+1))/Wallis.W m)=_
  rw [←square hm,sqrt_sq (by unfold ratio;positivity)]
theorem normalized_measured {ρ:ℝ} (h:0<ρ) :
    Tendsto (fun n:ℕ ↦ coeff n ρ/coeff 0 ρ/√(N n)) atTop (𝓝 (2/√π)) := by
  have A:=coefficient_large.comp (tendsto_add_atTop_nat 1)
  have T: Tendsto (fun n:ℕ ↦ (1:ℝ)/(n+1)) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add tendsto_const_nhds)
  have B := ((T.const_add 1).sqrt).inv₀ (by norm_num : √((1:ℝ)+0)≠0)
  have C:=A.mul B
  norm_num at C ⊢
  apply C.congr;intro n;rw [exact_rank h];unfold N
  have a:0<(n:ℝ)+1:=by positivity
  have E: 1+1/((n:ℝ)+1)=(n+2)/(n+1) := by field_simp [a.ne'] <;>ring
  rw [←one_div ((n:ℝ)+1)]
  simp only [Nat.cast_add,Nat.cast_one,E,Real.sqrt_div (by positivity : 0≤(n:ℝ)+2)]
  field_simp (disch:=positivity) <;>ring
#print axioms exact_rank
#print axioms normalized_measured
end AdS5CFT4.Localization.InstantonRankFactor


