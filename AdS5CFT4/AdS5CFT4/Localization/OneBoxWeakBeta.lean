import AdS5CFT4.Localization.OneBoxWeakIBP
import AdS5CFT4.Localization.GapBorelZeroMomentBase
/-! # Exact rational-beta weak radial integral
Reuse the already independently checked genuine real-shell integration
by parts theorem. The shifted Cauchy/Jacobi source integral has exactly
that shell shape; no extrapolation from small ranks. -/
noncomputable section
open MeasureTheory
namespace AdS5CFT4.Localization.OneBox
open GapBorel DGWThreeIBP

def Jweight(n:ℕ)(x:ℝ):ℝ:=1/(1+x^2)^(n+1)
def J(n:ℕ):ℝ:=∫x:ℝ,Jweight n x

theorem J_shell(n:ℕ)(x:ℝ):Jweight n x=shell 0 n (x^2):=by simp [Jweight,shell]

theorem J_integrable(n:ℕ):Integrable (Jweight n):=by
  change Integrable (fun x:ℝ↦Jweight n x)
  simp_rw [J_shell]
  exact shell_int 0 n (Nat.zero_le n)

theorem shell_diff(n:ℕ)(x:ℝ):shell 1 (n+1) (x^2)=Jweight n x-Jweight (n+1) x:=by
  unfold shell Jweight
  rw [pow_one,show n+1+1=n+2 by omega,pow_succ _ (n+1)]
  field_simp
  ring

theorem J_rec(n:ℕ):2*(n+1:ℝ)*J (n+1)=(2*n+1:ℝ)*J n:=by
  have H:=zero_recurrence 0 n (Nat.zero_le n)
  rw [show (∫r:ℝ,shell 0 n (r^2))=J n by simp_rw [←J_shell];rfl] at H
  have E:(∫r:ℝ,shell (0+1) (n+1) (r^2))=J n-J (n+1):=by
    change (∫r:ℝ,shell 1 (n+1) (r^2))=_
    simp_rw [shell_diff]
    rw [integral_sub (J_integrable n) (J_integrable (n+1))]
    rfl
  rw [E] at H
  push_cast at H
  nlinarith

theorem J_two:J 2=3*Real.pi/8:=by
  have A:=J_rec 0
  have B:=J_rec 1
  have C:J 0=Real.pi:=by simpa [J,Jweight,one_div] using integral_univ_inv_one_add_sq
  norm_num at A B
  rw [C] at A
  linarith

def betaWeight(n:ℕ)(x:ℝ):ℝ:=shell n (n+2) (x^2)
def betaR(n:ℕ):ℝ:=∫x:ℝ,betaWeight n x

theorem beta_weight_ratio(n:ℕ)(x:ℝ):betaWeight n x=x^(2*n)/(1+x^2)^(n+3):=by
  unfold betaWeight shell
  rw [pow_mul]

theorem beta_rec(n:ℕ):2*(n+3:ℝ)*betaR (n+1)=(2*n+1:ℝ)*betaR n:=by
  have H:=zero_recurrence n (n+2) (by omega)
  change ((n:ℝ)+1/2)*betaR n=(((n+2:ℕ):ℝ)+1)*betaR (n+1) at H
  push_cast at H
  nlinarith

theorem beta_zero:betaR 0=3*Real.pi/8:=by
  have E:(fun x:ℝ↦betaWeight 0 x)=Jweight 2:=by
    funext x
    rw [betaWeight,J_shell]
  simpa only [betaR,E,J] using J_two

theorem Aweight_beta(n:ℕ)(x:ℝ):Aweight n x=4*betaWeight (n+1) x:=by
  rw [beta_weight_ratio]
  unfold Aweight profile profile1
  rw [div_pow,←pow_mul]
  simp only [show 2*(n+1)=2*n+2 by omega,show n+1+3=n+4 by omega,pow_add]
  field_simp
  ring

theorem A_integral_beta(n:ℕ):(∫x:ℝ,Aweight n x)=4*betaR (n+1):=by
  simp_rw [Aweight_beta,integral_const_mul,betaR]

#print axioms beta_rec
#print axioms A_integral_beta
end AdS5CFT4.Localization.OneBox
