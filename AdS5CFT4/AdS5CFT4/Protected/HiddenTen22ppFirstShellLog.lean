import AdS5CFT4.Protected.HiddenTen22ppFirstShellBarnes
import AdS5CFT4.Protected.HiddenTen2244TwistEight
/-! Local double pole and unit-external spin-zero logarithm
at the first pp generalized-free shell, for all p=q+2≥2.
The physical tree generating-function and inverse-Mellin
contour prescription are explicit inputs. The result uses
the independently measured true Gamma/Barnes integral, not
an assumed OPE spectrum or all-state mixing matrix. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen.PairShell
open Complex MeasureTheory Filter
open AdS5CFT4.Protected.HiddenTen AdS5CFT4.Protected.HiddenTen.ThreeRow
open AdS5CFT4.SUSY.RChannel
open AdS5CFT4.Perturbative.Sphere
open scoped Topology

theorem outer_all_shell(q:ℕ):
 Tendsto (fun w:ℂ=>w^2*Gamma (w-q)*Gamma w) (𝓝[≠] 0)
   (𝓝 ((-1:ℂ)^q/(q.factorial:ℂ))):=by
 have A:=gamma_pole q
 have B:=gamma_pole 0
 norm_num [puncturedGamma] at B
 have H:=A.mul B
 rw [mul_one] at H
 exact H.congr' (Eventually.of_forall (fun w=>by simp [puncturedGamma] <;>ring))

theorem actual_all_shell_log(q:ℕ)(L:ℂ):
 Tendsto (fun w:ℂ=>w^2*Gamma (w-q)*Gamma w*logCharacter L w)
   (𝓝[≠] 0) (𝓝 (-L*((-1:ℂ)^q/(q.factorial:ℂ)))):=by
 convert (outer_all_shell q).mul (actual_character L) using 1 <;>ring

theorem actual_factorial_value(q:ℕ):
 exactValue q=
 ((q+3).factorial:ℝ)*((q+1).factorial:ℝ)*((q+2).factorial:ℝ)^2/
 (8*((q:ℝ)+1)*((2*q+5).factorial:ℝ)):=by
 unfold exactValue p
 rw [show (q:ℝ)+2+2=((q+3:ℕ):ℝ)+1 by push_cast;ring,
   show (q:ℝ)+2+1=((q+2:ℕ):ℝ)+1 by push_cast;ring,
   show 2*((q:ℝ)+2)+2=((2*q+5:ℕ):ℝ)+1 by push_cast;ring,
   show (q:ℝ)+2=((q+1:ℕ):ℝ)+1 by push_cast;ring]
 simp only [Real.Gamma_nat_eq_factorial]
 rw [show ((q+1:ℕ):ℝ)+1-1=(q:ℝ)+1 by push_cast;ring]

def physicalConstant(q:ℕ):ℝ→ℝ→ℝ:=polynomial44 (exactValue q/(q.factorial:ℝ)) 0 0 0 0 0

theorem actual_constant_singlet(q:ℕ):
 -2*projection 0 0 (physicalConstant q)=exactValue q/(q.factorial:ℝ):=by
 unfold physicalConstant
 rw [actual_singlet_projection44]
 ring

/-- Physical CHT unit-external factor 2 sqrt(2²p²)=4p;
Taylor 1/q! is in the singlet projection; outer Gamma
residue (−1)^q/q! and the right-closing sign are separate. -/
def unitShell(q:ℕ):ℝ:=
 -4*p q*((-1:ℝ)^q/(q.factorial:ℝ))*(-2*projection 0 0 (physicalConstant q))

theorem all_charge_unit_log(q:ℕ):unitShell q=
 -4*((q:ℝ)+2)*((-1:ℝ)^q)*((q+3).factorial:ℝ)*((q+1).factorial:ℝ)*
 ((q+2).factorial:ℝ)^2/
 (8*((q:ℝ)+1)*((2*q+5).factorial:ℝ)*(q.factorial:ℝ)^2):=by
 rw [unitShell,actual_constant_singlet,actual_factorial_value]
 unfold p
 simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]
 ring

theorem old_shell_checks:unitShell 1=9/35∧unitShell 2=FourRow.unitMixed24:=by
 rw [all_charge_unit_log,all_charge_unit_log,FourRow.measured_2244_spin_zero_log]
 norm_num [Nat.factorial]

#print axioms actual_all_shell_log
#print axioms all_charge_unit_log
#print axioms old_shell_checks
end AdS5CFT4.Protected.HiddenTen.PairShell
