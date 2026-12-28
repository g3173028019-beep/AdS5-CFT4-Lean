import AdS5CFT4.Gauge.RNDiracGeometry
import AdS5CFT4.Moduli.GlobalKGChart
/-! Actual spherical fünfbein for global AdS5 in dimensionless τ,ρ:
e^r=A dρ, e^t=A dτ, e^a=B σ^a, A=L secρ, B=L tanρ.
σ is the original noncoordinate quaternion unit-S³ frame.
The Lorentz lower-index spin connection follows from genuine
Cartan torsion including the angular frame bracket. No planar
black-brane spin connection is assumed for global geometry. -/
noncomputable section
namespace AdS5CFT4.Gauge.GlobalDirac
open Real Matrix Finset
open RNDirac (Ix eta)
open AdS4CFT3.OneLoop.Frame (eps)
open scoped BigOperators

def angularIndex(i:Fin 3):Ix:=i.succ.castSucc
def ae(i j k:Ix):ℝ:=
    if (i=1∧j=2∧k=3)∨(i=2∧j=3∧k=1)∨(i=3∧j=1∧k=2) then 1
    else if (i=1∧j=3∧k=2)∨(i=3∧j=2∧k=1)∨(i=2∧j=1∧k=3) then -1 else 0
theorem actual_angular_epsilon(i j k:Fin 3):
    ae (angularIndex i) (angularIndex j) (angularIndex k)=eps i j k:=by
  fin_cases i <;>fin_cases j <;>fin_cases k <;>norm_num [angularIndex,ae,eps]
def bracket (k i j:Ix):ℝ:=2*ae i j k
theorem actual_sphere_bracket {q:AdS4CFT3.OneLoop.Frame.H}(hq:‖q‖=1)(i j:Fin 3):
    VectorField.lieBracket ℝ (AdS4CFT3.OneLoop.Frame.frame i) (AdS4CFT3.OneLoop.Frame.frame j) q=
      ∑k:Fin 3,bracket (angularIndex k) (angularIndex i) (angularIndex j) •
        AdS4CFT3.OneLoop.Frame.frame k q:=by
  simp_rw [bracket,actual_angular_epsilon]
  exact AdS4CFT3.OneLoop.Frame.frame_lie_bracket i j q

def scale(A B:ℝ)(i:Ix):ℝ:=if i=0∨i=4 then A else B
def viel(A B:ℝ)(a μ:Ix):ℝ:=if a=μ then scale A B a else 0
def inverseViel(A B:ℝ)(a μ:Ix):ℝ:=if a=μ then (scale A B a)⁻¹ else 0
def induced(A B:ℝ)(i j:Ix):ℝ:=∑a:Ix,eta a*viel A B a i*viel A B a j
def dviel(AD BD:ℝ)(ν a μ:Ix):ℝ:=if ν=0∧a=μ then scale AD BD a else 0
def omegaRadial(A AD BD:ℝ)(μ a b:Ix):ℝ:=
    if μ=0 then 0 else if a=μ∧b=0 then eta μ*scale AD BD μ/A
      else if b=μ∧a=0 then -(eta μ*scale AD BD μ/A) else 0
def omegaAngular(μ a b:Ix):ℝ:=ae μ b a
def omega(A AD BD:ℝ)(μ a b:Ix):ℝ:=omegaRadial A AD BD μ a b+omegaAngular μ a b

theorem coframe_inverse {A B:ℝ}(ap:0<A)(bp:0<B)(i j:Ix):
    (∑a:Ix,viel A B i a*inverseViel A B a j)=if i=j then 1 else 0:=by
  have S(i:Ix):scale A B i≠0:=by unfold scale;split_ifs <;>positivity
  simp [viel,inverseViel,ite_mul,mul_ite]
  split_ifs with E
  · subst j;simp [S]
  · simp [E]
theorem actual_metric_pair (A B:ℝ)(u v:Ix→ℝ):
    (∑i:Ix,∑j:Ix,u i*induced A B i j*v j)=
      A^2*(u 0*v 0-u 4*v 4)+B^2*(u 1*v 1+u 2*v 2+u 3*v 3):=by
  norm_num [induced,eta,viel,scale,Fin.sum_univ_succ]
  ring

theorem connection_antisymm(A AD BD:ℝ)(μ a b:Ix):
    omega A AD BD μ a b+omega A AD BD μ b a=0:=by
  fin_cases μ <;>fin_cases a <;>fin_cases b <;>
    norm_num [omega,omegaRadial,omegaAngular,ae,eta,scale] <;>ring

theorem actual_Cartan_torsion {A B:ℝ}(ap:0<A)(bp:0<B)(AD BD:ℝ)(ν a μ:Ix):
    dviel AD BD ν a μ-dviel AD BD μ a ν-
      ∑k:Ix,bracket k ν μ*viel A B a k+
      (∑j:Ix,eta a*(omega A AD BD ν a j*viel A B j μ-
        omega A AD BD μ a j*viel A B j ν))=0:=by
  fin_cases ν <;>fin_cases a <;>fin_cases μ <;>
    norm_num [dviel,omega,omegaRadial,omegaAngular,ae,bracket,eta,viel,scale,Fin.sum_univ_succ] <;>
    field_simp [ap.ne',bp.ne'] <;>ring

def A(L ρ:ℝ):ℝ:=L/cos ρ
def B(L ρ:ℝ):ℝ:=L*sin ρ/cos ρ
def AD(L ρ:ℝ):ℝ:=L*sin ρ/(cos ρ)^2
def BD(L ρ:ℝ):ℝ:=L/(cos ρ)^2
theorem frame_pos {L ρ:ℝ}(lp:0<L)(sp:0<sin ρ)(cp:0<cos ρ):
    0<A L ρ∧0<B L ρ:=by unfold A B;constructor <;>positivity
theorem actual_A_jet {L ρ:ℝ}(cp:0<cos ρ):HasDerivAt (A L) (AD L ρ) ρ:=by
  convert (hasDerivAt_const ρ L).div (Real.hasDerivAt_cos ρ) cp.ne' using 1
  · rfl
  · unfold AD;ring
theorem actual_B_jet {L ρ:ℝ}(cp:0<cos ρ):HasDerivAt (B L) (BD L ρ) ρ:=by
  have H:=((Real.hasDerivAt_sin ρ).const_mul L).div (Real.hasDerivAt_cos ρ) cp.ne'
  convert H using 1
  · rfl
  · unfold BD
    have E:=sin_sq_add_cos_sq ρ
    field_simp [cp.ne']
    linear_combination -L*E
theorem actual_physical_scale_jet {L ρ:ℝ}(cp:0<cos ρ)(i:Ix):
    HasDerivAt (fun r=>scale (A L r) (B L r) i) (scale (AD L ρ) (BD L ρ) i) ρ:=by
  by_cases h:i=0∨i=4
  · simpa [scale,h] using actual_A_jet (L:=L) cp
  · simpa [scale,h] using actual_B_jet (L:=L) cp

open AdS5CFT4.Moduli.GlobalKG (compactDiag)
theorem actual_global_metric {L ρ:ℝ}(lp:0<L)(sp:0<sin ρ)(cp:0<cos ρ):
    -(A L ρ)^2=compactDiag L (sin ρ^2) 0 ∧
    (A L ρ)^2=compactDiag L (sin ρ^2) 1*(2*sin ρ*cos ρ)^2 ∧
    (B L ρ)^2=compactDiag L (sin ρ^2) 2:=by
  have E:1-sin ρ^2=cos ρ^2:=by linarith [sin_sq_add_cos_sq ρ]
  norm_num [compactDiag,A,B]
  rw [E]
  exact ⟨by ring,by field_simp [sp.ne',cp.ne'];ring,by ring⟩
#print axioms actual_sphere_bracket
#print axioms actual_Cartan_torsion
#print axioms actual_physical_scale_jet
#print axioms actual_global_metric
end AdS5CFT4.Gauge.GlobalDirac
