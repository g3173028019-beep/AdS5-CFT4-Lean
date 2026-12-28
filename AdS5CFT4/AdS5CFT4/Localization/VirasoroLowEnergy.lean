import AdS5CFT4.Localization.VirasoroEuler
import AdS5CFT4.Localization.MassKernel
/-! # Crossing-enforced α′³ and α′⁵ structures in the real tree level string amplitude
Bounds come from each Euler factor of the actual Gamma ratio and are
uniform in its product cutoff. The degree-one term cancels, and crossing
collapses the cubic and fifth power sums exactly, at *any* real kinematics
with s+t+u=0 and all |dimensionless channels|≤1/2. -/
open Real Finset Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.VirasoroLowEnergy
open VirasoroEuler IIBR4Constant

def term3 (x y z : ℝ) := 2*x*y*z
def term5 (x y z : ℝ) := x*y*z*(x^2+y^2+z^2)
def maj (x y z : ℝ) := 4*(|x|^7+|y|^7+|z|^7)
def poly (a : ℝ) := 2*a+(2/3)*a^3+(2/5)*a^5

theorem remainder {a : ℝ} (h : |a|≤1/2) : |log ((1+a)/(1-a))-poly a|≤4*|a|^7 := by
  have A := Real.sum_range_sub_log_div_le (show |a|<1 by linarith) 3
  norm_num [sum_range_succ] at A
  have C : 1/2≤1-a^2 := by have := abs_le.mp h;nlinarith only [mul_nonneg (show 0≤1/2-a by linarith) (show 0≤1/2+a by linarith)]
  have D : |a|^7/(1-a^2) ≤ 2*|a|^7 := by apply (div_le_iff₀ (by linarith)).2;nlinarith only [mul_nonneg (pow_nonneg (abs_nonneg a) 7) (sub_nonneg.mpr C)]
  unfold poly
  have EQ : log ((1+a)/(1-a))-(2*a+2/3*a^3+2/5*a^5)=2*(1/2*log ((1+a)/(1-a))-(a+a^3/3+a^5/5)) := by ring
  rw [EQ,abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ))]
  apply (mul_le_mul_of_nonneg_left (A.trans D) (by norm_num : 0≤(2:ℝ))).trans_eq;ring

theorem bounded {q : ℝ} (h : |q|≤1/2) (j : ℕ) : |q/p j|≤1/2 := by
  have P : 1≤p j := by unfold p;linarith only [Nat.cast_nonneg (α:=ℝ) j]
  rw [abs_div,abs_of_pos (by linarith : 0<p j)]
  exact (div_le_iff₀ (by linarith)).2 (by linarith)

theorem crossing {x y z : ℝ} (h : x+y+z=0) (j : ℕ) : poly (x/p j)+poly (y/p j)+poly (z/p j)=term3 x y z*(1/(p j)^3)+term5 x y z*(1/(p j)^5) := by
  have Z : z= -x-y := by linarith
  rw [Z];unfold poly term3 term5;ring

theorem local_bound {x y z : ℝ} (h : x+y+z=0) (hx : |x|≤1/2) (hy : |y|≤1/2) (hz : |z|≤1/2) (j : ℕ) :
    |(row x j+row y j+row z j)-(term3 x y z*(1/(p j)^3)+term5 x y z*(1/(p j)^5))|≤maj x y z*(1/(p j)^7) := by
  have P : 0<p j := by unfold p;positivity
  rw [←crossing h];unfold row
  have T (a b c d e f : ℝ) : |(a+b+c)-(d+e+f)|≤|a-d|+|b-e|+|c-f| := by
    rw [show a+b+c-(d+e+f)=(a-d+(b-e))+(c-f) by ring];exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  apply (T ..).trans
  apply (add_le_add (add_le_add (remainder (bounded hx j)) (remainder (bounded hy j))) (remainder (bounded hz j))).trans_eq
  simp only [abs_div,abs_of_pos P,div_pow,maj];ring

theorem spectrum {k : ℕ} (hk : 1<k) : HasSum (fun j : ℕ ↦1/(p j)^k) (zeta k) := by
  have E : zeta k=MassKernel.moment k := by
    unfold zeta MassKernel.moment;rw [tsum_pnat_eq_tsum_succ (f:=fun n : ℕ ↦1/(n:ℝ)^k)]
    apply tsum_congr;intro j;unfold MassKernel.p;push_cast;ring
  rw [E];exact (MassKernel.sum_moment hk).hasSum

theorem log_band {x y z : ℝ} (h : x+y+z=0) (hx : |x|≤1/2) (hy : |y|≤1/2) (hz : |z|≤1/2) :
    |log (amplitude x y z)-(term3 x y z*zeta 3+term5 x y z*zeta 5)|≤maj x y z*zeta 7 := by
  let F (j : ℕ) := row x j+row y j+row z j
  let P (j : ℕ) := term3 x y z*(1/(p j)^3)+term5 x y z*(1/(p j)^5)
  have A := euler_limit h hx hy hz
  have U := (((spectrum (k:=3) (by decide)).mul_left (term3 x y z)).add ((spectrum (k:=5) (by decide)).mul_left (term5 x y z))).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have V := ((spectrum (k:=7) (by decide)).mul_left (maj x y z)).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  apply le_of_tendsto_of_tendsto' (A.sub U).abs V;intro n
  change |(∑j∈range (n+1),F j)-(∑j∈range (n+1),P j)|≤_
  rw [←sum_sub_distrib];exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ ↦local_bound h hx hy hz j))
#print axioms log_band
end AdS5CFT4.Localization.VirasoroLowEnergy
