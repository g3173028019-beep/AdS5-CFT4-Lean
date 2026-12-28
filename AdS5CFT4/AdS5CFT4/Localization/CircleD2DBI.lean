import AdS5CFT4.Moduli.D3ProbeQuartic
import AdS5CFT4.Localization.CircleReduction
/-! # Independent Abelian Maxwell normalization from D3 and D2 DBI
Reuse Moduli's true D3 single-magnetic-block determinant at h=1.
For D2, compute the original 3×3 Lorentz metric Plus F determinant.
The actual small-B ratio after subtracting the brane rest energy
gives T_p(2πα')²/2. This fixes the charge-one e4²=2πg_s and
e3²=g_s'/√α', independently of the field-theory reduction.
Standard Dp tensions in the string-frame convention are input.
-/
noncomputable section
open Real Matrix Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.CircleD2DBI
open Moduli.Probe4 CircleReduction

def T2(gs α:ℝ):ℝ:=1/((2*Real.pi)^2*gs*α*sqrt α)
def magnetic2(s:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=
  !![-1,0,0;0,1,s;0,-s,1]
theorem actual_D2det(s:ℝ):-(magnetic2 s).det=1+s^2:=by
  norm_num [magnetic2,Matrix.det_fin_three];ring
def actualD2energy(gs α B:ℝ):ℝ:=T2 gs α*(sqrt (-(magnetic2 (2*Real.pi*α*B)).det)-1)
def actualD3energy(gs α B:ℝ):ℝ:=-magLag (tension3 gs α) 1 (2*Real.pi*α*B)
def smallB(T c B:ℝ):ℝ:=T*(sqrt (1+(c*B)^2)-1)
theorem literal_D2(gs α B:ℝ):actualD2energy gs α B=smallB (T2 gs α) (2*Real.pi*α) B:=by
  rw [actualD2energy,actual_D2det,smallB]
theorem literal_D3(gs α B:ℝ):actualD3energy gs α B=smallB (tension3 gs α) (2*Real.pi*α) B:=by
  rw [actualD3energy,(lagrangians (by norm_num:(0:ℝ)<1) (tension3 gs α) (2*Real.pi*α*B)).1]
  unfold smallB
  simp;ring
theorem smallB_limit(T c:ℝ):
    Tendsto (fun B:ℝ↦smallB T c B/B^2) (𝓝[≠] 0) (𝓝 (T*c^2/2)):=by
  let f:=fun B:ℝ↦T*c^2/(sqrt (1+(c*B)^2)+1)
  have C:Continuous f:=by unfold f;apply Continuous.div₀ (by fun_prop) (by fun_prop);intro B;positivity
  have E:f 0=T*c^2/2:=by simp [f];ring
  rw [←E]
  apply C.continuousAt.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with B N
  have Z:B≠0:=N
  have H:sqrt (1+(c*B)^2)^2=1+(c*B)^2:=sq_sqrt (by positivity)
  have P:0<sqrt (1+(c*B)^2)+1:=by positivity
  have S:(sqrt (1+(c*B)^2)-1)*(sqrt (1+(c*B)^2)+1)=(c*B)^2:=by nlinarith only [H]
  unfold f smallB
  rw [show sqrt (1+(c*B)^2)-1=(c*B)^2/(sqrt (1+(c*B)^2)+1) from (eq_div_iff P.ne').2 S]
  field_simp [P.ne',Z]
  <;>ring

def e4(gs:ℝ):ℝ:=2*Real.pi*gs
def eD2(gs α:ℝ):ℝ:=gs/sqrt α
theorem D3_Maxwell{gs α:ℝ}(G:0<gs)(A:0<α):
    Tendsto (fun B:ℝ↦actualD3energy gs α B/B^2) (𝓝[≠] 0) (𝓝 (1/(2*e4 gs))):=by
  simp_rw [literal_D3]
  have H:=smallB_limit (tension3 gs α) (2*Real.pi*α)
  have E:tension3 gs α*(2*Real.pi*α)^2/2=1/(2*e4 gs):=by
    unfold tension3 e4
    field_simp [G.ne',A.ne',Real.pi_ne_zero]
    <;>ring
  rwa [E] at H
theorem D2_Maxwell{gs α:ℝ}(G:0<gs)(A:0<α):
    Tendsto (fun B:ℝ↦actualD2energy gs α B/B^2) (𝓝[≠] 0) (𝓝 (1/(2*eD2 gs α))):=by
  simp_rw [literal_D2]
  have H:=smallB_limit (T2 gs α) (2*Real.pi*α)
  have E:T2 gs α*(2*Real.pi*α)^2/2=1/(2*eD2 gs α):=by
    unfold T2 eD2
    field_simp [G.ne',A.ne',Real.pi_ne_zero,(sqrt_pos.mpr A).ne']
    nlinarith only [sq_sqrt A.le]
  rwa [E] at H
#print axioms actual_D2det
#print axioms D3_Maxwell
#print axioms D2_Maxwell
end AdS5CFT4.Localization.CircleD2DBI
