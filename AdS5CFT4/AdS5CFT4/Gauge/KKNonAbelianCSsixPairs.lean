import AdS5CFT4.Gauge.KKNonAbelianElectricForm
/-! Actual ordered epsilon coefficient in the physical
four-index wedge. Six partitions pair by even symmetry
of the two index-pair permutation and yield the original
factor 1/8 rather than an independent CS input. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix
def eq7EpsilonWedge(F:X→X→Mat)(μ ν ρ σ:X)(i j:I):ℝ:=
    (epsContract (F μ ν) (F ρ σ) i j+epsContract (F ρ σ) (F μ ν) i j-
      epsContract (F μ ρ) (F ν σ) i j-epsContract (F ν σ) (F μ ρ) i j+
      epsContract (F μ σ) (F ν ρ) i j+epsContract (F ν ρ) (F μ σ) i j)/8

private theorem combine_six(a b c d e f:ℝ)(hab:a=b)(hcd:c=d)(hef:e=f):
    a/4-c/4+e/4=(a+b-c-d+e+f)/8:=by linarith

theorem actual_eq7_CS_coefficient(F:X→X→Mat)(hf:∀μ ν,skew (F μ ν))(μ ν ρ σ:X)(i j:I):
    CS4 F μ ν ρ σ i j=eq7EpsilonWedge F μ ν ρ σ i j:=by
  have A:=actual_epsilon_pf_matrix (F μ ν) (F ρ σ) (hf μ ν) (hf ρ σ) i j
  have C:=actual_epsilon_pf_matrix (F μ ρ) (F ν σ) (hf μ ρ) (hf ν σ) i j
  have E:=actual_epsilon_pf_matrix (F μ σ) (F ν ρ) (hf μ σ) (hf ν ρ) i j
  have H:=congrArg₂ (fun a b:ℝ=>a+b) (congrArg₂ (fun a b:ℝ=>a-b) A C) E
  exact H.trans (combine_six _ _ _ _ _ _
    (epsContract_comm (F μ ν) (F ρ σ) i j)
    (epsContract_comm (F μ ρ) (F ν σ) i j)
    (epsContract_comm (F μ σ) (F ν ρ) i j))
#print axioms actual_eq7_CS_coefficient
end AdS5CFT4.Gauge.KKNonAbelian
