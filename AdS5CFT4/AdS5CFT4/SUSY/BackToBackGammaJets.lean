import AdS5CFT4.Localization.VirasoroLowEnergy
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
/-! # A single Fourier-recoil Gamma ratio
Reuse the genuine Euler factors and the rigorously bounded odd Taylor
remainder of the Virasoro tree amplitude. Here the linear log divergence
is not canceled by crossing, but by the real Euler–Mascheroni harmonic
limit. This yields ζ3/ζ5 in the single-channel regularized recoil
generator with a uniform seventh-order majorant. -/
open Real Filter Finset
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.RecoilGamma
open AdS5CFT4.Localization.VirasoroEuler AdS5CFT4.Localization.VirasoroLowEnergy AdS5CFT4.Localization.IIBR4Constant
def reg(q:ℝ):=2*eulerMascheroniConstant*q+log (Gamma (1+q))-log (Gamma (1-q))
def term(q:ℝ)(j:ℕ):=2*q/p j-row q j
def harmonicBand(n:ℕ):=∑j∈range (n+1),1/p j
theorem harmonic_eq(n:ℕ):harmonicBand n=(harmonic (n+1):ℚ):=by
  unfold harmonicBand harmonic p;push_cast;simp [one_div]
theorem euler_term {q:ℝ}(h:|q|≤1/2):
    Tendsto (fun N:ℕ↦∑j∈range (N+1),term q j) atTop (𝓝 (reg q)):=by
  have A:=((GammaSeq_tendsto_Gamma (1-q)).log (Gamma_pos_of_pos (small h).1).ne').sub
    ((GammaSeq_tendsto_Gamma (1+q)).log (Gamma_pos_of_pos (small h).2).ne')
  have B:Tendsto (fun N:ℕ↦harmonicBand N-log N) atTop (𝓝 eulerMascheroniConstant):=by
    have T:=Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
    have C:= (Real.tendsto_log_comp_add_sub_log 1).comp tendsto_natCast_atTop_atTop
    have V:=T.add C
    convert V using 1
    · ext N;simp [harmonic_eq] <;>ring
    · simp
  have T:=(B.const_mul (2*q)).sub A
  have E:2*q*eulerMascheroniConstant-(log (Gamma (1-q))-log (Gamma (1+q)))=reg q:=by unfold reg;ring
  rw [←E];apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N H
  change 2*q*(harmonicBand N-log N)-ls q N=(∑j∈range (N+1),term q j)
  unfold term;rw [sum_sub_distrib,ls_eq h H]
  simp_rw [div_eq_mul_inv];rw [←mul_sum];simp [harmonicBand,div_eq_mul_inv] <;>ring
/-- Compare each single-channel Euler factor to the cubic and quintic jet. -/
def polynomial(q:ℝ)(j:ℕ):=-(2/3:ℝ)*q^3*(1/(p j)^3)-(2/5:ℝ)*q^5*(1/(p j)^5)
theorem term_bound {q:ℝ}(h:|q|≤1/2)(j:ℕ):
    |term q j-polynomial q j|≤4*|q|^7*(1/(p j)^7):=by
  have B:=remainder (bounded h j)
  have P:0<p j:=by unfold p;positivity
  have X:term q j-polynomial q j=-(row q j-poly (q/p j)):=by
    unfold term polynomial poly;ring
  rw [X,abs_neg]
  unfold row
  have E:4*|q/p j|^7=4*|q|^7*(1/(p j)^7):=by rw [abs_div,abs_of_pos P,div_pow];ring
  rw [←E];exact B
theorem band {q:ℝ}(h:|q|≤1/2):
    |reg q+2/3*q^3*zeta 3+2/5*q^5*zeta 5|≤4*|q|^7*zeta 7:=by
  have A:=euler_term h
  have U:=(((spectrum (k:=3) (by decide)).mul_left (-(2/3:ℝ)*q^3)).sub
    ((spectrum (k:=5) (by decide)).mul_left ((2/5:ℝ)*q^5))).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have V:=((spectrum (k:=7) (by decide)).mul_left (4*|q|^7)).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have T:=le_of_tendsto_of_tendsto' (A.sub U).abs V (fun N↦by
    change |(∑j∈range (N+1),term q j)-(∑j∈range (N+1),polynomial q j)|≤_
    rw [←sum_sub_distrib];exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j _↦term_bound h j)))
  convert T using 1;congr 1;ring
#print axioms euler_term
#print axioms band
end AdS5CFT4.SUSY.RecoilGamma
