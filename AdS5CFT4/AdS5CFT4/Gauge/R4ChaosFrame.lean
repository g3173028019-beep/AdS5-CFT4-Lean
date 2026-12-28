import AdS5CFT4.Moduli.D3BlackEinstein
/-! Five-dimensional Einstein-frame W⁴ corrected metric in areal
radius r0, arXiv:1811.09641 (3.1)--(3.8), L=1. Supplied first-order
background; this is NOT the ten-dimensional Einstein radial gauge
used by the string-frame trailing probe (different T(r0)).
Compute the true null Killing connection from its metric. -/
noncomputable section
namespace AdS5CFT4.Gauge.R4Chaos
open Real AdS5CFT4.Moduli.Black Ix
open Filter
open scoped Topology
def y(H r:ℝ):ℝ:=H^4/r^4
def Zvv(H γ r:ℝ):ℝ:=1-γ*(75*y H r+75*(y H r)^2-45*(y H r)^3)
def Zvr(H γ r:ℝ):ℝ:=1-120*γ*(y H r)^3
def F(H γ r:ℝ):ℝ:=lapse 1 H r*Zvv H γ r
def metric(H γ r:ℝ):Ix→Ix→ℝ
  | .v,.v=> -F H γ r
  | .v,.r | .r,.v=>Zvr H γ r
  | .x i,.x j=>if i=j then r^2 else 0
  | _,_=>0
def inverse(H γ r:ℝ):Ix→Ix→ℝ
  | .v,.r | .r,.v=>1/Zvr H γ r
  | .r,.r=>F H γ r/(Zvr H γ r)^2
  | .x i,.x j=>if i=j then 1/r^2 else 0
  | _,_=>0

theorem actual_inverse {H γ r:ℝ}(hr:0<r)(B:Zvr H γ r≠0)(i j:Ix):
    sum5 (fun k=>inverse H γ r i k*metric H γ r k j)=delta i j:=by
  cases i <;>cases j <;>simp [sum5,inverse,metric,delta,ite_mul,mul_ite]
  all_goals repeat' split_ifs at *
  all_goals try simp_all
  all_goals field_simp [B,hr.ne'] <;>ring

theorem horizon_data {H:ℝ}(hH:0<H)(γ:ℝ):
    y H H=1 ∧ Zvv H γ H=1-105*γ ∧ Zvr H γ H=1-120*γ ∧ F H γ H=0:=by
  have Y:y H H=1:=by unfold y;field_simp [hH.ne']
  have N:=AdS5CFT4.Moduli.Black.horizon_data (by norm_num:0<(1:ℝ)) hH
  refine ⟨Y,?_,?_,?_⟩
  · unfold Zvv;rw [Y];ring
  · unfold Zvr;rw [Y];ring
  · unfold F;rw [N.1,zero_mul]
theorem actual_F_jet {H:ℝ}(hH:0<H)(γ:ℝ):
    HasDerivAt (F H γ) (4*H*(1-105*γ)) H:=by
  have Y:DifferentiableAt ℝ (y H) H:=by
    unfold y
    exact (differentiableAt_const _).div ((differentiableAt_id (𝕜:=ℝ) (x:=H)).pow 4) (pow_ne_zero 4 hH.ne')
  have Z:DifferentiableAt ℝ (Zvv H γ) H:=by unfold Zvv;fun_prop
  have A:=lapse_derivative 1 H hH
  have R:=A.fun_mul Z.hasDerivAt
  convert R using 1
  · rfl
  · have D:=AdS5CFT4.Moduli.Black.horizon_data (by norm_num:0<(1:ℝ)) hH
    rw [←A.deriv,D.2.1,D.1,(horizon_data hH γ).2.1];ring

def christoffel(H γ r:ℝ)(k a b:Ix):ℝ:=sum5 fun p=>
    inverse H γ r k p / 2 *
    (coordPartial a (fun t=>metric H γ t p b) r+
    coordPartial b (fun t=>metric H γ t p a) r-
    coordPartial p (fun t=>metric H γ t a b) r)
def surfaceGravity(H γ:ℝ):ℝ:=christoffel H γ H .v .v .v
theorem actual_null_killing {H γ:ℝ}(hH:0<H)(hb:1-120*γ≠0)(i:Ix):
    christoffel H γ H i .v .v=if i=.v then 2*H*(1-105*γ)/(1-120*γ) else 0:=by
  have J:deriv (fun t=>metric H γ t .v .v) H= -(4*H*(1-105*γ)):=(actual_F_jet hH γ).neg.deriv
  have B:Zvr H γ H=1-120*γ:=(horizon_data hH γ).2.2.1
  have FF:F H γ H=0:=(horizon_data hH γ).2.2.2
  unfold christoffel
  cases i <;>norm_num [sum5,coordPartial,inverse,J,B,FF]
  all_goals field_simp [hb] <;>ring

def temperature(H γ:ℝ):ℝ:=surfaceGravity H γ/(2*π)
theorem actual_temp {H γ:ℝ}(hH:0<H)(hb:1-120*γ≠0):
    temperature H γ=H/π*((1-105*γ)/(1-120*γ)):=by
  unfold temperature surfaceGravity
  rw [actual_null_killing hH hb]
  simp only [if_true]
  field_simp [pi_ne_zero,hb] <;>ring
theorem temp_jet {H:ℝ}(hH:0<H):
    temperature H 0=H/π∧HasDerivAt (temperature H) (15*H/π) 0:=by
  refine ⟨by rw [actual_temp hH (by norm_num)];norm_num,?_⟩
  have J:=(((hasDerivAt_const (0:ℝ) (1:ℝ)).sub
      ((hasDerivAt_id' (0:ℝ)).const_mul 105)).div
      ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub
      ((hasDerivAt_id' (0:ℝ)).const_mul 120)) (by norm_num)).const_mul (H/π)
  have c:∀ᶠ t in 𝓝 (0:ℝ),t<1/120:=eventually_lt_nhds (by norm_num)
  have E:temperature H=ᶠ[𝓝 (0:ℝ)] (fun t=>H/π*((1-105*t)/(1-120*t))) :=by
    filter_upwards [c] with t ht;exact actual_temp hH (by linarith)
  apply (J.congr_of_eventuallyEq E).congr_deriv
  norm_num [Pi.sub_apply];ring
#print axioms actual_inverse
#print axioms actual_F_jet
#print axioms actual_null_killing
#print axioms temp_jet
end AdS5CFT4.Gauge.R4Chaos
