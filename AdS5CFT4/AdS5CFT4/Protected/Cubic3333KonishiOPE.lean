import AdS5CFT4.Protected.Cubic3333OneLoopWard
import AdS5CFT4.Protected.KonishiBoxShortDistance
/-! An independent weak one-loop C33K leading OPE comparison.
The newly derived finite-color A1 graph is multiplied by the
actual Euclidean scalar box. Every fixed R-polarization projection
normalized on the identity tensor has the same leading limit:
the extra weight-three Ward factor contains only O(U) corrections
to that leading constant. The physical selected leading primary
matching and absence of additional surviving contributions are
explicit inputs, not inferred as a statement about all couplings. -/
noncomputable section
namespace AdS5CFT4.Protected.CubicColor
open Real Filter AdS5CFT4.Protected.KonishiVertex
open AdS5CFT4.Protected.KonishiBox (sectionBox short_distance_constant)
open scoped Topology

def wardThree(u S T:ℝ):ℝ:=Ward2222.invariantPref u 1 S T*(1+u*S+u*T)
def wardResidual(u S T:ℝ):ℝ:=
 let a:=S+T
 let b:= S^2+T^2-2*S*T-S-T
 let c:= S*T
 a+b+u*(c+a*b)+u^2*a*c

theorem exact_ward_residual(u S T:ℝ):wardThree u S T=1+u*wardResidual u S T:=by
 unfold wardThree wardResidual Ward2222.invariantPref
 ring

lemma box_times_u_zero:Tendsto (fun u:ℝ=>u*sectionBox u) (𝓝[>] 0) (𝓝 0):=by
 have A:Tendsto (fun u:ℝ=>u) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
 have H:=tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ)<1 by norm_num)
 simp only [rpow_one] at H
 have T:=(A.mul short_distance_constant).sub H
 simp only [zero_mul,sub_zero] at T
 apply T.congr
 intro u
 ring

def source3(N:ℕ)(S T u:ℝ):ℝ:=realLoopScale N*sectionBox u*wardThree u S T

def leading3(N:ℕ):ℝ:=(finiteKonishiCurve N 3)^2*gammaSlope N/2

theorem physical_source3_constant{N:ℕ}(hN:3≤N)(S T:ℝ):
 Tendsto (fun u:ℝ=>source3 N S T u-leading3 N*log u)
 (𝓝[>] 0) (𝓝 (-((finiteKonishiCurve N 3)^2*gammaSlope N))):=by
 have D:ContinuousAt (fun u:ℝ=>wardResidual u S T) 0:=by unfold wardResidual;fun_prop
 have E:Tendsto (fun u:ℝ=>wardResidual u S T) (𝓝[>] 0) (𝓝 (wardResidual 0 S T)):=D.tendsto.mono_left nhdsWithin_le_nhds
 have Z:=(box_times_u_zero.mul E).const_mul (realLoopScale N)
 simp only [zero_mul,mul_zero] at Z
 have L:=short_distance_constant.const_mul (realLoopScale N)
 have H:=independent_konishi_coefficient hN
 have K:realLoopScale N*2= -((finiteKonishiCurve N 3)^2*gammaSlope N):=by linarith only [H]
 have G:=L.add Z
 rw [K,add_zero] at G
 apply G.congr
 intro u
 unfold source3 leading3
 rw [exact_ward_residual]
 linear_combination -(log u)*H

lemma positive_c3{N:ℕ}(hN:3≤N):0 < finiteKonishiCurve N 3:=by
 have hn:(3:ℝ)≤N:=by exact_mod_cast hN
 unfold finiteKonishiCurve
 exact div_pos (by norm_num) (sqrt_pos.mpr (by nlinarith))

theorem actual_C33K_first{N:ℕ}(hN:3≤N)(S T c1:ℝ)
 (matchOPE:Tendsto (fun u:ℝ=>source3 N S T u-
   (2*finiteKonishiCurve N 3*c1+leading3 N*log u)) (𝓝[>] 0) (𝓝 0)):
 c1/(finiteKonishiCurve N 3)= -3*(N:ℝ)/(8*π^2):=by
 have H:=matchOPE.const_add (2*finiteKonishiCurve N 3*c1)
 simp only [add_zero] at H
 have E:Tendsto (fun u:ℝ=>source3 N S T u-leading3 N*log u)
   (𝓝[>] 0) (𝓝 (2*finiteKonishiCurve N 3*c1)):=H.congr (fun u=>by ring)
 have Q:=tendsto_nhds_unique E (physical_source3_constant hN S T)
 have P:finiteKonishiCurve N 3≠0:=(positive_c3 hN).ne'
 have A:c1= -(gammaSlope N/2)*finiteKonishiCurve N 3:=by
   apply mul_left_cancel₀ P
   linear_combination Q/2
 rw [A,mul_div_cancel_right₀ _ P,gammaSlope_read]
 ring

#print axioms exact_ward_residual
#print axioms physical_source3_constant
#print axioms actual_C33K_first
end AdS5CFT4.Protected.CubicColor
