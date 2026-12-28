import AdS5CFT4.Gauge.GlobalGravitonTensorBinding
/-! True tensor normal-mode metric profile in the original ingoing
global coordinates. For the tensor harmonic T of degree ℓ≥2,
H(v,r)=cos(w τ(v,r))·h_ℓn(x(r)), with frequency w=4+ℓ+2n.
The compact scalar polynomial h comes from the independently
verified global AdS5 KG radial theorem at Δ=4, while the actual
tensor-wave reduction and its clock/areal derivatives were checked
from the original metric. -/
noncomputable section
namespace AdS5CFT4.Gauge.GlobalGraviton
open Real Set Filter
open scoped Topology
namespace TensorMode
open AdS5CFT4.Moduli.GlobalKG
def w(l n:ℕ):ℝ:=omega 4 l n
def profile(L:ℝ)(l n:ℕ)(u:ℝ):ℝ:=mode 4 l n (compact L u)
def c(L:ℝ)(l n:ℕ)(v u:ℝ):ℝ:=cos (w l n*globalTime L v u)
def sinPart(L:ℝ)(l n:ℕ)(v u:ℝ):ℝ:=sin (w l n*globalTime L v u)
def H(L:ℝ)(l n:ℕ)(v u:ℝ):ℝ:=c L l n v u*profile L l n u
def pD(L:ℝ)(l n:ℕ)(u:ℝ):ℝ:=modeD 4 l n (compact L u)*compactD L u
def pDD(L:ℝ)(l n:ℕ)(u:ℝ):ℝ:=modeDD 4 l n (compact L u)*(compactD L u)^2+
    modeD 4 l n (compact L u)*compactDD L u
def Hv(L:ℝ)(l n:ℕ)(v u:ℝ):ℝ:= -(w l n/L)*sinPart L l n v u*profile L l n u
def Hr(L:ℝ)(l n:ℕ)(v u:ℝ):ℝ:= -(w l n*timeR L u)*sinPart L l n v u*profile L l n u+
    c L l n v u*pD L l n u
def Hvr(L:ℝ)(l n:ℕ)(v u:ℝ):ℝ:= -(w l n)^2/L*timeR L u*c L l n v u*profile L l n u-
    w l n/L*sinPart L l n v u*pD L l n u
def Hrr(L:ℝ)(l n:ℕ)(v u:ℝ):ℝ:= (-(w l n)^2*(timeR L u)^2*c L l n v u-
    w l n*timeRR L u*sinPart L l n v u)*profile L l n u-
    2*w l n*timeR L u*sinPart L l n v u*pD L l n u+c L l n v u*pDD L l n u

theorem profile_first {L u:ℝ}(lp:0<L)(hu:0<u)(l n:ℕ):
    HasDerivAt (profile L l n) (pD L l n u) u:=by
  have p:=compact_region lp hu
  exact (actual_mode_first 4 l n p.1 p.2).comp u (actual_compact_first lp hu)

theorem ordinary_modeD_jet(l n:ℕ){x:ℝ}(xp:0<x)(xh:x<1):
    HasDerivAt (modeD 4 l n) (modeDD 4 l n x) x:=by
  apply (actual_mode_second 4 l n xp xh).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (show x∈Ioo (0:ℝ) 1 from ⟨xp,xh⟩)] with y hy
  exact (actual_mode_first 4 l n hy.1 hy.2).deriv.symm

theorem profile_second {L u:ℝ}(lp:0<L)(hu:0<u)(l n:ℕ):
    HasDerivAt (pD L l n) (pDD L l n u) u:=by
  have R:=compact_region lp hu
  have A:=ordinary_modeD_jet l n R.1 R.2
  have B:=actual_compact_first lp hu
  have C:=actual_compact_second lp hu
  have D:=(A.comp u B).fun_mul C
  convert D using 1
  · rfl
  · unfold pDD;simp only [Function.comp_apply];ring

theorem actual_H_v {L:ℝ}(lp:0<L)(l n:ℕ)(v u:ℝ):
    HasDerivAt (fun z=>H L l n z u) (Hv L l n v u) v:=by
  have A:HasDerivAt (fun z=>globalTime L z u) (1/L) v:=by
    unfold globalTime
    exact ((hasDerivAt_id v).div_const L).sub_const _
  have B:=((A.const_mul (w l n)).cos).mul_const (profile L l n u)
  convert B using 1
  · rfl
  · unfold Hv sinPart;ring

theorem c_radial {L u:ℝ}(lp:0<L)(hu:0<u)(l n:ℕ)(v:ℝ):
    HasDerivAt (c L l n v) (-(w l n*timeR L u)*sinPart L l n v u) u:=by
  have A:=actual_time_r (v:=v) lp hu
  have B:=(A.const_mul (w l n)).cos
  convert B using 1
  · rfl
  · unfold sinPart;ring

theorem s_radial {L u:ℝ}(lp:0<L)(hu:0<u)(l n:ℕ)(v:ℝ):
    HasDerivAt (sinPart L l n v) (w l n*timeR L u*c L l n v u) u:=by
  have A:=actual_time_r (v:=v) lp hu
  have B:=(A.const_mul (w l n)).sin
  convert B using 1
  · rfl
  · unfold c;ring

theorem actual_H_r {L u:ℝ}(lp:0<L)(hu:0<u)(l n:ℕ)(v:ℝ):
    HasDerivAt (H L l n v) (Hr L l n v u) u:=by
  exact (c_radial lp hu l n v).fun_mul (profile_first lp hu l n)

theorem actual_H_vr {L u:ℝ}(lp:0<L)(hu:0<u)(l n:ℕ)(v:ℝ):
    HasDerivAt (Hv L l n v) (Hvr L l n v u) u:=by
  have A:=(s_radial lp hu l n v).const_mul (-(w l n/L))
  have B:=A.fun_mul (profile_first lp hu l n)
  convert B using 1
  · rfl
  · unfold Hvr;ring

theorem actual_H_rr {L u:ℝ}(lp:0<L)(hu:0<u)(l n:ℕ)(v:ℝ):
    HasDerivAt (Hr L l n v) (Hrr L l n v u) u:=by
  have A:=((actual_time_rr lp hu).const_mul (-(w l n))).fun_mul (s_radial lp hu l n v)
  have B:=A.fun_mul (profile_first lp hu l n)
  have C:=(c_radial lp hu l n v).fun_mul (profile_second lp hu l n)
  have E:=B.add C
  convert E using 1
  · funext r; unfold Hr;simp only [Pi.add_apply];ring
  · unfold Hrr;ring

theorem actual_scalar_EF_mode {L u:ℝ}(lp:0<L)(hu:0<u)(l n:ℕ)(v:ℝ):
    efScalarJet L u l (H L l n v u) (Hv L l n v u) (Hr L l n v u)
       (Hvr L l n v u) (Hrr L l n v u)=0:=by
  let x:=compact L u
  let C:=c L l n v u
  let S:=sinPart L l n v u
  let p:=profile L l n u
  let d:=modeD 4 l n x
  let dd:=modeDD 4 l n x
  have xp:=compact_region lp hu
  have R:=physical_mode_radial 4 l n xp.1 xp.2
  have W:=actual_wave_transform lp hu l (C*p) (-w l n*S*p) (C*d)
      (-(w l n)^2*C*p) (-w l n*S*d) (C*dd)
  have E:efScalarJet L u l (H L l n v u) (Hv L l n v u) (Hr L l n v u)
        (Hvr L l n v u) (Hrr L l n v u)=
      efScalarJet L u l (C*p) ((-w l n*S*p)/L)
        (timeR L u*(-w l n*S*p)+compactD L u*(C*d))
        (timeR L u*(-(w l n)^2*C*p)/L+compactD L u*(-w l n*S*d)/L)
        ((timeR L u)^2*(-(w l n)^2*C*p)+2*timeR L u*compactD L u*(-w l n*S*d)+
          (compactD L u)^2*(C*dd)+timeRR L u*(-w l n*S*p)+compactDD L u*(C*d)):=by
    unfold efScalarJet H Hv Hr Hvr Hrr pD pDD C S p d dd x
    ring
  rw [E,W]
  unfold radialJet at R
  have R0:4*x*(1-x)*dd+(8-4*x)*d+((w l n)^2-(l:ℝ)*(l+2)/x)*p=0:=by
    simpa only [x,dd,d,p,profile,w,show (4:ℝ)*(4-4)=0 by norm_num,zero_div,sub_zero] using R
  have B:4*x*(1-x)*(C*dd)+(8-4*x)*(C*d)-(-(w l n)^2*C*p)-
      (l:ℝ)*(l+2)/x*(C*p)=0:=by linear_combination C*R0
  change (1-x)/L^2*_=0
  rw [B,mul_zero]

def jets(L:ℝ)(l n:ℕ)(v u:ℝ)(T:Tensor)(D:D1)(DD:D2):Jets:=
    ⟨H L l n v u,Hv L l n v u,Hr L l n v u,
      -(w l n/L)^2*H L l n v u,Hvr L l n v u,Hrr L l n v u,T,D,DD⟩

theorem actual_tensor_mode {L u:ℝ}(lp:0<L)(hu:0<u)(l n:ℕ)(v:ℝ)
    (T:Tensor)(D:D1)(DD:D2)(tr:Finset.sum Finset.univ (fun i=>T i i)=0)
    (symm:∀i j,T i j=T j i)
    (eig:∀i j,intrinsicRough (jets L l n v u T D DD) i j=
      -((l:ℝ)*(l+2)-2)*T i j)(i j:Fin 3):
    tensorResidual L u (jets L l n v u T D DD) i j=0:=by
  rw [actual_TT_tensor_wave lp hu _ l tr symm eig]
  change u^2*efScalarJet L u l (H L l n v u) (Hv L l n v u)
      (Hr L l n v u) (Hvr L l n v u) (Hrr L l n v u)*T i j=0
  rw [actual_scalar_EF_mode lp hu,mul_zero,zero_mul]
#print axioms profile_first
#print axioms actual_H_r
#print axioms actual_H_vr
#print axioms actual_H_rr
#print axioms actual_tensor_mode
end TensorMode
end AdS5CFT4.Gauge.GlobalGraviton
