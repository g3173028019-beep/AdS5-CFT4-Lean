import AdS5CFT4.Perturbative.NearBMNLSZKinematics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
/-! # True near-plane-wave rapidities of the asymptotic chain.
Source hep-th/0611169 Eq.(6.11),(6.16); κ=2π/√λ, physical chain
momentum κ p. Keep the exact sin/cos rapidities, including the
continuous sinc extension, rather than stipulating their expansion.
Only nonzero positive p are used for the selected comparison. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NearBMN
open Real Complex Filter
open scoped Topology
open AdS5CFT4.Perturbative.GiantMagnon.Fluct (omega omega_pos omega_sq omega_jet)

def scale (p κ : ℝ) : ℝ := p*Real.sinc (κ*p/2)
def radius (p κ : ℝ) : ℝ := (1+omega (scale p κ))/scale p κ
def rapid0 (p : ℝ) : ℝ := (1+omega p)/p

theorem scale_zero (p : ℝ) : scale p 0=p := by simp [scale,Real.sinc_zero]
theorem scale_cont (p : ℝ) : Continuous (scale p) :=
  (Real.continuous_sinc.comp (by fun_prop : Continuous (fun κ : ℝ=>κ*p/2))).const_mul p
theorem scale_limit (p : ℝ) : Tendsto (scale p) (𝓝 0) (𝓝 p) := by
  simpa [scale_zero] using (scale_cont p).continuousAt.tendsto (x:=0)

theorem scale_relation (p κ : ℝ) : κ*scale p κ=2*Real.sin (κ*p/2) := by
  unfold scale
  by_cases H:κ*p/2=0
  · rw [H,Real.sinc_zero,Real.sin_zero,mul_zero,mul_one]
    linarith
  · rw [Real.sinc_of_ne_zero H]
    have S:κ*p≠0:=by intro E;apply H;rw [E,zero_div]
    rcases mul_ne_zero_iff.mp S with ⟨K,P⟩
    field_simp [H,S,K,P] <;>ring

theorem energy_limit (p : ℝ) : Tendsto (fun κ=>omega (scale p κ)) (𝓝 0) (𝓝 (omega p)) :=
  (omega_jet p).continuousAt.tendsto.comp (scale_limit p)
theorem radius_limit {p : ℝ} (P : p≠0) : Tendsto (radius p) (𝓝 0) (𝓝 (rapid0 p)) := by
  unfold radius rapid0
  exact ((energy_limit p).const_add 1).div (scale_limit p) P

def xp (p κ : ℝ) : ℂ := Complex.exp ((κ*p/2:ℝ)*I)*(radius p κ:ℂ)
def xm (p κ : ℝ) : ℂ := Complex.exp (-((κ*p/2:ℝ):ℂ)*I)*(radius p κ:ℂ)

theorem xp_limit {p : ℝ} (P : p≠0) : Tendsto (xp p) (𝓝 0) (𝓝 (rapid0 p:ℂ)) := by
  have L: Tendsto (fun κ:ℝ=>((κ*p/2:ℝ):ℂ)*I) (𝓝 0) (𝓝 0) := by
    simpa using ((show Continuous (fun κ:ℝ=>((κ*p/2:ℝ):ℂ)*I) by fun_prop).continuousAt.tendsto (x:=0))
  have R:Tendsto (fun κ:ℝ=>(radius p κ:ℂ)) (𝓝 0) (𝓝 (rapid0 p:ℂ)):=tendsto_ofReal_iff.mpr (radius_limit P)
  unfold xp
  simpa using (Complex.continuous_exp.continuousAt.tendsto.comp L).mul R
theorem xm_limit {p : ℝ} (P : p≠0) : Tendsto (xm p) (𝓝 0) (𝓝 (rapid0 p:ℂ)) := by
  have L: Tendsto (fun κ:ℝ=> -((κ*p/2:ℝ):ℂ)*I) (𝓝 0) (𝓝 0) := by
    simpa using ((show Continuous (fun κ:ℝ=> -((κ*p/2:ℝ):ℂ)*I) by fun_prop).continuousAt.tendsto (x:=0))
  have R:Tendsto (fun κ:ℝ=>(radius p κ:ℂ)) (𝓝 0) (𝓝 (rapid0 p:ℂ)):=tendsto_ofReal_iff.mpr (radius_limit P)
  unfold xm
  simpa using (Complex.continuous_exp.continuousAt.tendsto.comp L).mul R

theorem rapid0_gt_one {p : ℝ} (P : 0<p) : 1<rapid0 p := by
  unfold rapid0
  apply (lt_div_iff₀ P).mpr
  have H:=energy_abs p
  rw [abs_of_pos P] at H
  linarith

theorem actual_rapidity_jump (p κ : ℝ) (H : scale p κ≠0) :
    xp p κ-xm p κ=I*(κ:ℂ)*(1+(omega (scale p κ):ℂ)) := by
  have S:((scale p κ:ℝ):ℂ)≠0:=by exact_mod_cast H
  have E:(κ:ℂ)*(scale p κ:ℂ)=2*(Real.sin (κ*p/2):ℂ):=by exact_mod_cast scale_relation p κ
  unfold xp xm
  simp only [Complex.exp_mul_I,←Complex.ofReal_sin,←Complex.ofReal_cos,Complex.cos_neg,
    Complex.sin_neg,Complex.ofReal_neg]
  have J:(radius p κ:ℂ)=(1+(omega (scale p κ):ℂ))/(scale p κ:ℂ):=by unfold radius;push_cast;rfl
  rw [J]
  field_simp [S]
  linear_combination -I*(1+(omega (scale p κ):ℂ))*E

/-- The source Eq.(6.9) ratio uses four actual rapidities. A factor
of the common scalar phase cancels before taking the limit. -/
def ratio (A B C D : ℂ) :=
  1-(1-1/(A*D))/(1-1/(A*C))*((D-B)/(C-B))

theorem ratio_factor (A B C D : ℂ) (HA : A≠0) (HC : C≠0) (HD : D≠0)
    (H : 1-1/(A*C)≠0) (J : C-B≠0) :
    ratio A B C D=(C-D)*(1-B/(A*C*D))/((1-1/(A*C))*(C-B)) := by
  have T:A*C-1≠0 := by
    intro E
    apply H
    field_simp [HA,HC]
    simpa using E
  have V:(-1:ℂ)+C*A≠0 := by simpa [sub_eq_add_neg,add_comm,mul_comm] using T
  unfold ratio
  field_simp [HA,HC,HD,H,J,T,V] <;>ring_nf <;>field_simp [V,T] <;>ring

end AdS5CFT4.Perturbative.NearBMN
#print axioms AdS5CFT4.Perturbative.NearBMN.actual_rapidity_jump
#print axioms AdS5CFT4.Perturbative.NearBMN.ratio_factor
