import AdS5CFT4.SUSY.BaryonBPSBoundary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
open Real Filter Set MeasureTheory
open scoped Topology
namespace AdS5CFT4.Moduli.D5BaryonLocalizedEnergy
open AdS5CFT4.SUSY.BaryonBPS
noncomputable section
def A(θ:ℝ):ℝ:=delta θ*cos θ-displacement θ*sin θ
def B(θ:ℝ):ℝ:=delta θ*sin θ+displacement θ*cos θ
def energy(r v θ:ℝ):ℝ:=sqrt ((r^2+v^2)*(delta θ^2+displacement θ^2))
/-- Actual electric Legendre elimination, before specializing the profile. -/
theorem actual_legendre{r v d e:ℝ}(dp:0<d)(Q:0<r^2+v^2-e^2):
 let q:=sqrt (r^2+v^2-e^2)
 let D:=d*e/q
 D*e+d*q=sqrt ((r^2+v^2)*(d^2+D^2)):=by
 dsimp only
 let q:=sqrt (r^2+v^2-e^2)
 let D:=d*e/q
 have qp:0<q:=sqrt_pos.mpr Q
 have Q2:q^2=r^2+v^2-e^2:=sq_sqrt Q.le
 have H:D*e+d*q=d*(r^2+v^2)/q:=by unfold D;field_simp [qp.ne'];linear_combination Q2
 have P:0≤D*e+d*q:=by rw [H];positivity
 have E0:d^2+D^2=d^2*(r^2+v^2)/q^2:=by
   unfold D; rw [div_pow]; field_simp [qp.ne']; linear_combination Q2
 have E:(D*e+d*q)^2=(r^2+v^2)*(d^2+D^2):=by rw [H,E0,div_pow]; ring
 have S:=congrArg sqrt E
 rw [sqrt_sq P] at S
 exact S
theorem B_jet(θ:ℝ):HasDerivAt B (A θ) θ:=by
 unfold B A delta
 have J:=(((hasDerivAt_sin θ).pow 4).mul (hasDerivAt_sin θ)).add ((gauss_jet θ).mul (hasDerivAt_cos θ))
 apply J.congr_deriv
 unfold delta;try simp only [Nat.reduceSub,Nat.cast_ofNat,Pi.pow_apply];ring
lemma A_exact(θ:ℝ):A θ=3/2*eta θ*sin θ:=by unfold A delta displacement;ring
lemma Apos{θ:ℝ}(hp:0<θ)(hπ:θ<π):0<A θ:=by
 rw [A_exact];exact mul_pos (mul_pos (by norm_num) (eta_pos hp)) (sinp hp hπ)
lemma A_pi:A π=0:=by simp [A_exact]
lemma B_zero:B 0=0:=by simp [B,delta,displacement,eta]
lemma B_pi:B π=3*π/2:=by simp [B,delta,displacement,eta] <;> ring
lemma rotation(θ:ℝ):A θ^2+B θ^2=delta θ^2+displacement θ^2:=by
 unfold A B
 linear_combination (delta θ^2+displacement θ^2)*sin_sq_add_cos_sq θ

theorem actual_calibration(r v θ:ℝ):
 energy r v θ^2=(r*A θ+v*B θ)^2+(v*A θ-r*B θ)^2 ∧ r*A θ+v*B θ≤energy r v θ:=by
 have H:energy r v θ^2=(r^2+v^2)*(delta θ^2+displacement θ^2):=by unfold energy;rw [sq_sqrt (by positivity)]
 have E:energy r v θ^2=(r*A θ+v*B θ)^2+(v*A θ-r*B θ)^2:=by
   rw [H];linear_combination -(r^2+v^2)*rotation θ
 refine ⟨E,le_of_sq_le_sq (by nlinarith [sq_nonneg (v*A θ-r*B θ)]) (by unfold energy;positivity)⟩

theorem actual_selected_density{C θ:ℝ}(Cp:0<C)(hp:0<θ)(hπ:θ<π):
 energy (radius C θ) (slope C θ) θ=radius C θ*A θ+slope C θ*B θ:=by
 have P:=radius_pos Cp hp hπ
 have aa:=Apos hp hπ
 have J:=original_slope_BPS Cp hp hπ
 change slope C θ/radius C θ=B θ/A θ at J
 have K: slope C θ*A θ=radius C θ*B θ:=by simpa only [mul_comm] using (div_eq_div_iff P.ne' aa.ne').mp J
 have D:(slope C θ)=radius C θ*B θ/A θ:=(eq_div_iff aa.ne').mpr K
 have N:0≤radius C θ*A θ+slope C θ*B θ:=by
   rw [D,show radius C θ*B θ/A θ*B θ=radius C θ*B θ^2/A θ by ring];positivity
 have E:energy (radius C θ) (slope C θ) θ^2=(radius C θ*A θ+slope C θ*B θ)^2:=by
   rw [(actual_calibration (radius C θ) (slope C θ) θ).1,K,sub_self];ring
 have H:=congrArg sqrt E
 rw [sqrt_sq (by unfold energy;positivity),sqrt_sq N] at H
 exact H
#print axioms actual_legendre
#print axioms B_jet
#print axioms actual_calibration
#print axioms actual_selected_density
end
end AdS5CFT4.Moduli.D5BaryonLocalizedEnergy
