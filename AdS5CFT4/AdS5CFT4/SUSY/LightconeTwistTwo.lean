import AdS5CFT4.SUSY.ZeroBalancedBoundary
import AdS5CFT4.SUSY.LorentzInversionGamma

/-! The first crossed twist-two power in the lightcone expansion
of an equal-dimension-two four-point function, from Caron-Huot
arXiv:1703.00278v2 (4.13)-(4.14). This leaf computes the actual
Gamma transform quotient and its logarithmic numerator from the
preceding separate analytic results. Identifying this isolated
leading-power readout with a particular physical anomalous
dimension requires the stated leading single-exchange OPE input;
no uniform bound on a sum of physical crossed blocks is assumed. -/
noncomputable section
namespace AdS5CFT4.SUSY.LightconeTwistTwo
open Real Filter LorentzInversion FreeCurrents PositiveBlock ZeroBalanced
open scoped Topology

theorem identity_shift(k:ℕ)(hk:0<k):
 closedCoef k 1/closedCoef k 2=1/(height k*(height k-1)):=by
 have H:0<height k:=height_pos k
 have J:0<height k-1:=by unfold height;linarith [show (0:ℝ)<(k:ℝ) by exact_mod_cast hk]
 have M:0<2*height k-1:=by linarith
 have G:=Gamma_add_one H.ne'
 have I:Gamma (height k)=(height k-1)*Gamma (height k-1):=by
  simpa only [sub_add_cancel] using Gamma_add_one J.ne'
 unfold closedCoef alpha beta
 simp only [add_sub_cancel_right,sub_self,add_zero,Real.Gamma_one,one_pow,mul_one]
 rw [show height k+2-1=height k+1 by ring,show height k+(1-2)=height k-1 by ring]
 rw [G,show Gamma (2:ℝ)=1 by norm_num]
 field_simp [(Gamma_pos_of_pos H).ne',(Gamma_pos_of_pos J).ne',
   (Gamma_pos_of_pos M).ne',H.ne',J.ne']
 nlinarith only [I]

/-- Exchange spin is l, height=(Δ+spin)/2=l+1 at twist two;
p is the external OPE product in unit-lightcone block convention. -/
def leadingRead(k l:ℕ)(p:ℝ):ℝ:=
 -2*p*A l*(closedCoef k 1/closedCoef k 2)

theorem actual_read(k l:ℕ)(hk:0<k)(p:ℝ):
 leadingRead k l p= -2*p*A l/(height k*(height k-1)):=by
 rw [leadingRead,identity_shift k hk]
 ring

theorem log_weights:A 0=1∧A 1=6∧A 2=30:=by
 norm_num [A,TwistFour.fac,Nat.factorial]

theorem three_selected(k:ℕ)(hk:0<k)(s j t:ℝ):
 leadingRead k 0 s= -2*s/(height k*(height k-1)) ∧
 leadingRead k 1 j= -12*j/(height k*(height k-1)) ∧
 leadingRead k 2 t= -60*t/(height k*(height k-1)):=by
 rw [actual_read k 0 hk,actual_read k 1 hk,actual_read k 2 hk,
   log_weights.1,log_weights.2.1,log_weights.2.2]
 constructor
 · ring
 constructor <;> ring

theorem scaled_ratio_limit:
 Tendsto (fun k:ℕ=>height k^2*(closedCoef k 1/closedCoef k 2)) atTop (𝓝 1):=by
 have H:Tendsto (fun k:ℕ=>(k:ℝ)⁻¹) atTop (𝓝 0):=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
 have G:=tendsto_const_nhds.add H (a:=1)
 rw [add_zero] at G
 apply G.congr'
 filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
 have kn:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
 have hn:height k≠0:=(height_pos k).ne'
 rw [identity_shift k hk]
 unfold height at *
 field_simp [kn,show (k:ℝ)+1≠0 by positivity]
 <;>ring

theorem read_limit(l:ℕ)(p:ℝ):
 Tendsto (fun k:ℕ=>height k^2*leadingRead k l p) atTop (𝓝 (-2*p*A l)):=by
 have G:=scaled_ratio_limit.const_mul (-2*p*A l)
 rw [mul_one] at G
 refine G.congr (fun k=>?_ )
 unfold leadingRead
 ring

#print axioms identity_shift
#print axioms actual_read
#print axioms three_selected
#print axioms scaled_ratio_limit
#print axioms read_limit
end AdS5CFT4.SUSY.LightconeTwistTwo
