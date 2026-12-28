import AdS5CFT4.Protected.TenGreenRadialODE
import AdS5CFT4.Protected.TenGreenLocalHyperbolicTaylor
/-! Use the actual KK radial kernel already independently solving
the unreduced scalar equation. The physical unit-source factor
1/(2π²) is the historical TenGreenRadialFlux result. Do not
replace the original Green by a guessed WKB exponential. -/
noncomputable section
namespace AdS5CFT4.Protected.TenGreen.Local
open Real Filter Set
open scoped Topology

def canonical(k:ℕ)(s:ℝ):ℝ:=Radial.raw k (exp (-s))/(2*π^2)

theorem exact_sinh(k:ℕ){s:ℝ}(hs:0<s):
 canonical k s=exp (-((k:ℝ)+2)*s)*
   (((k:ℝ)+2)*sinh s+cosh s)/(8*π^2*sinh s^3):=by
 let r:=exp (-s)
 have hr:0<r:=exp_pos _
 have hr1:r<1:=exp_lt_one_iff.mpr (by linarith)
 have Q:0<1-r^2:=by nlinarith
 have E:exp (-((k:ℝ)+2)*s)=r^(k+2):=by
   rw [←exp_nat_mul];congr 1;push_cast;ring
 have S:sinh s=(r⁻¹-r)/2:=by
   rw [Real.sinh_eq]
   unfold r;rw [exp_neg,inv_inv]
 have C:cosh s=(r⁻¹+r)/2:=by
   rw [Real.cosh_eq]
   unfold r;rw [exp_neg,inv_inv]
 rw [E,S,C]
 unfold canonical Radial.raw Radial.basis
 change (((k:ℝ)+3)* (r^(k+3+1)/(1-r^2)^(2+1))-
   ((k:ℝ)+1)*(r^(k+5+1)/(1-r^2)^(2+1)))/(2*π^2)=_
 rw [show k+3+1=k+2+2 by omega,show k+5+1=k+2+4 by omega,pow_add r (k+2) 2,pow_add r (k+2) 4]
 norm_num
 have V:r⁻¹-r≠0:=by
   rw [show r⁻¹-r=(1-r^2)/r by field_simp [hr.ne'] <;> ring]
   exact div_ne_zero Q.ne' hr.ne'
 field_simp [pi_ne_zero,Q.ne',hr.ne',V] <;>ring

def A(σ h:ℝ):ℝ:=sinh (σ*h)/h
def B(σ h:ℝ):ℝ:=cosh (σ*h)
def scaled(σ h:ℝ):ℝ:=exp (-σ)*(A σ h+B σ h)/(8*π^2*A σ h^3)
def flat(σ:ℝ):ℝ:=exp (-σ)*(σ+1)/(8*π^2*σ^3)
def invCharge(k:ℕ):ℝ:=((k:ℝ)+2)⁻¹

theorem actual_scaled(k:ℕ){σ:ℝ}(hσ:0<σ):
 canonical k (σ*invCharge k)/((k:ℝ)+2)^3=scaled σ (invCharge k):=by
 have K:0<(k:ℝ)+2:=by positivity
 have H:0 < invCharge k:=inv_pos.mpr K
 have S:0<σ*invCharge k:=mul_pos hσ H
 rw [exact_sinh k S]
 unfold scaled A B invCharge
 have Ex: -((k:ℝ)+2)*(σ*((k:ℝ)+2)⁻¹)= -σ:=by field_simp [K.ne']
 rw [Ex]
 field_simp [pi_ne_zero,K.ne', (sinh_pos_iff.mpr (show 0<σ*((k:ℝ)+2)⁻¹ from S)).ne'] <;>ring

lemma inv_charge_limit:Tendsto invCharge atTop (𝓝[>] (0:ℝ)):=by
 have K:Tendsto (fun k:ℕ=>(k:ℝ)+2) atTop atTop:=tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
 have T:=tendsto_inv_atTop_zero.comp K
 apply tendsto_nhdsWithin_iff.mpr
 refine ⟨T,Eventually.of_forall (fun k=>?_ )⟩
 change 0 < invCharge k
 exact inv_pos.mpr (by positivity)

#print axioms exact_sinh
#print axioms actual_scaled
#print axioms inv_charge_limit
end AdS5CFT4.Protected.TenGreen.Local
