import AdS5CFT4.SUSY.TwistSixEulerTower
import AdS5CFT4.SUSY.TwistSixOddTelescope
import AdS5CFT4.SUSY.TwistSixMixedExistence

/-! # The full mixed OPE moment from a separately defined 2233 tree Mellin amplitude
The nonzero off-diagonal entry is not guessed from the 2222 mean or from
the eigenvalues. Summing the actual 4d Gauss primary blocks gives the
transformed s=6 double-pole residue of the independent amplitude. This
is a local tree residue; no global 2233 inverse contour nor all-twist
bootstrap or finite-c correlator is claimed. -/
open Real MeasureTheory Filter
noncomputable section
namespace AdS5CFT4.SUSY.MixedRow
open TwistFour MixedSix StrongIntegrated BetaContour OneLoopLC

def common (l:ℕ):ℝ:=fac (l+4)^2/fac (2*l+8)
def unitMixed (l:ℕ):ℝ:=18*common l
def block (l:ℕ)(z:ℝ):=collinear 1 l z

theorem head_common (l:ℕ):head (1+l)=20*common l:=by
  unfold head common;rw [show 1+l+3=l+4 by omega,show 2*(1+l)+6=2*l+8 by omega];ring

theorem physical_projection {V:ℝ}(v:0<V)(h:V≤1):
    HasSum (fun i:ℕ↦unitMixed (2*i)*block (2*i) (1-V)) (row V).re:=by
  let z:=1-V
  have Z:0≤z:=sub_nonneg.mpr h
  have D:z<1:=by unfold z;linarith
  have T:HasSum (fun n↦z^n*carry 1 n) (40*∫x,integrand z x):=by
    apply ((integrated_series Z D).mul_left 40).congr_fun;intro n;rw [←coefficient];ring
  have S:=(full_tower 1 Z D T).mul_left (9/10:ℝ)
  rw [euler_value v,Complex.ofReal_re]
  change HasSum _ (36*∫x,integrand z x)
  convert S.congr_fun (g:=fun i:ℕ↦unitMixed (2*i)*block (2*i) z) (fun i↦by
    unfold unitMixed block;rw [head_common];ring) using 1
  ring

/-- Conversion: a=1/(4c), and the raw external two-point normalizations
of <O₂O₂O₃O₃> contribute 2·3. After restoring (126), the independently
derived all-spin tower is precisely the measured 432 mixing datum. -/
theorem source_units (l:ℕ):(4*(2*3):ℝ)*unitMixed l=common l*m23:=by
  unfold unitMixed m23;ring

/-- One-loop 2222 primary weight in the same unit-external 1/c² expansion.
The charge-two pair supplies raw normalization 2·2; γ=η/2 because
the dimensions shift by 2aη = (1/c)η/2. The factor 1/8 is from the
double logarithm, not part of the GFF norm. -/
def singletWeight (l:ℕ):ℝ:=(common l/4)*moment (solution l)/32

theorem resolvents (l:ℕ):singletWeight l=
    9*head (1+l)*(7/((l+1:ℝ)*(l+8))-6/((l+2:ℝ)*(l+7))):=by
  rw [singletWeight,quantum,head_common];unfold a2 a3 m22 m23;field_simp;ring

theorem positive_primary (l:ℕ):0<singletWeight l:=by
  have C:0<common l:=by unfold common;positivity [fp (l+4),fp (2*l+8)]
  have M:0<moment (solution l):=lt_trans (by unfold m22;positivity [p2 l]) (strict _)
  unfold singletWeight;positivity

#print axioms physical_projection
#print axioms resolvents
end AdS5CFT4.SUSY.MixedRow
