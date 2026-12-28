import AdS5CFT4.Gauge.R4TrailingImplicit
/-! Actual classical F1 Nambu-Goto pullback and conjugate flux in
the specified corrected string-frame metric. This is not an added
R⁴ correction directly to the worldsheet action. The local
stationary solution must obey the conserved canonical momentum
and be regular at its induced Killing horizon; these constraints
determine the flux. The sign is the physical trailing orientation. -/
noncomputable section
namespace AdS5CFT4.Gauge.R4Trailing
open Real Matrix
open scoped BigOperators
def bulk3(A B C:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=!![-A,0,0;0,B,0;0,0,C]
def tangent2(v s:ℝ):Matrix (Fin 2) (Fin 3) ℝ:=!![1,v,0;0,s,1]
def induced(A B C v s:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=tangent2 v s*bulk3 A B C*(tangent2 v s)ᵀ
def radicand(A B C v s:ℝ):ℝ:= (A-B*v^2)*C+A*B*s^2
def area (A B C v s:ℝ):ℝ:=sqrt (radicand A B C v s)
def momentum (A B C v s:ℝ):ℝ:=A*B*s/area A B C v s

theorem actual_induced(A B C v s:ℝ):induced A B C v s=
    !![-A+B*v^2,B*v*s;B*v*s,C+B*s^2]:=by
  ext i j;fin_cases i <;>fin_cases j <;>
    norm_num [induced,tangent2,bulk3,Matrix.mul_apply,Fin.sum_univ_three] <;>ring <;>simp
theorem actual_determinant(A B C v s:ℝ): -(induced A B C v s).det=radicand A B C v s:=by
  rw [actual_induced,Matrix.det_fin_two]
  norm_num [radicand];ring

theorem area_jet {A B C v s:ℝ}(h:0<radicand A B C v s):
    HasDerivAt (area A B C v) (momentum A B C v s) s:=by
  have D:HasDerivAt (radicand A B C v) (2*A*B*s) s:=by
    convert (((hasDerivAt_pow 2 s).const_mul (A*B)).const_add ((A-B*v^2)*C)) using 1 <;>
      first | funext t;unfold radicand;ring | ring
  apply (D.sqrt h.ne').congr_deriv
  unfold momentum area;ring

theorem actual_worldsheet_flux {A B C v s:ℝ}(hp:0<B)(hv:0<v)(hs:0<s)(z:A=B*v^2):
    (induced A B C v s) 0 0=0 ∧ momentum A B C v s=B*v:=by
  have E:radicand A B C v s=(B*v*s)^2:=by unfold radicand;rw [z];ring
  constructor
  · rw [actual_induced,z]
    norm_num
  · rw [momentum,area,E,sqrt_sq (by positivity),z]
    field_simp [hp.ne',hv.ne',hs.ne'] <;>ring

/-- This condition explicitly includes existence of a stationary
regular trailing graph crossing the locally selected worldsheet
horizon. It is not a claim of existence of a global string for
arbitrary corrected couplings. -/
theorem original_flux_at_horizon {L H γ r v s J:ℝ}(hl:0<L)(hr:0<r)(hv:0<v)(hs:0<s)
    (root:horizonRatio γ (y H r)=v^2)
    (conserved:J=momentum (temporal L H γ r) (spatial L H γ r) (radial L H γ r) v s):
    (induced (temporal L H γ r) (spatial L H γ r) (radial L H γ r) v s) 0 0=0 ∧
      J=v*spatial L H γ r:=by
  have hp:=spatial_pos hl hr H γ
  have H:temporal L H γ r=spatial L H γ r*v^2:=by
    have V:=ratio_original hl hr H γ
    rw [root] at V
    simpa [mul_comm] using (div_eq_iff hp.ne').mp V
  obtain ⟨A,B⟩:=actual_worldsheet_flux hp hv hs H
  rw [conserved,B]
  exact ⟨A,mul_comm _ _⟩
#print axioms actual_induced
#print axioms actual_determinant
#print axioms area_jet
#print axioms original_flux_at_horizon
end AdS5CFT4.Gauge.R4Trailing
