import AdS5CFT4.Gauge.ShearRealJostKernel
/-! # Actual neutral D3 tensor optical potential and physical falloffs
The true inverse tortoise s=σ(x) has 0<s<1. Its Schwarzian-free
canonical potential V=3f(5+3s⁴)/(4s²) is nonnegative throughout the
exterior, grows at most 24/x² near the UV, and is bounded on every
away-from-UV half-line. These are the actual potential of the tensor
transformation, not a model barrier. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.Stability
open Real Complex Set Filter
open RealFrequency
open scoped Topology
def V (x:ℝ):ℝ:=pot (σ x)
theorem potential_nonneg {x:ℝ} (h:0<x):0≤V x:=by
  have s:=(inverse_spec h).1
  unfold V pot
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (bpos ⟨s.1.le,s.2⟩).le) (by positivity)) (by positivity)
theorem pot_upper {s:ℝ} (h:s∈Ioo (0:ℝ) 1):pot s≤6/s^2:=by
  have f:=bpos ⟨h.1.le,h.2⟩
  have r4:s^4≤1:=by simpa using pow_le_pow_left₀ h.1.le h.2.le 4
  have f1:black s≤1:=by unfold black;linarith [pow_nonneg h.1.le 4]
  have A:black s*(5+3*s^4)≤8:=by
    calc _≤1*8:=mul_le_mul f1 (by linarith) (by positivity) zero_le_one
         _=_:=by norm_num
  unfold pot
  apply (div_le_div_iff₀ (mul_pos (by norm_num) (pow_pos h.1 2)) (pow_pos h.1 2)).mpr
  nlinarith [mul_nonneg (show 0≤s^2 by positivity) (sub_nonneg.mpr A)]
theorem inverse_lower {x:ℝ} (hx:0<x) (h:x≤1/2):x/2≤σ x:=by
  obtain ⟨p,e⟩:=inverse_spec hx
  have lo:=inverse_bound hx
  have s:σ x≤1/2:=lo.2.trans h
  have q:(σ x)^4≤1/16:=by have z:=pow_le_pow_left₀ p.1.le s 4;norm_num at z;exact z
  have f:0<black (σ x):=bpos ⟨p.1.le,p.2⟩
  have ff:1≤5*black (σ x):=by unfold black;linarith
  have ss:(σ x)^5≤σ x:=by rw [pow_succ'];nlinarith [mul_nonneg p.1.le (show 0≤1-(σ x)^4 by linarith)]
  have b:(σ x)^5/(5*black (σ x))≤σ x:=by
    apply (div_le_iff₀ (by positivity)).mpr
    calc _≤σ x:=ss
         _≤_:=by nlinarith [mul_nonneg p.1.le (sub_nonneg.mpr ff)]
  have d:=(deviation p).2
  rw [e] at d;linarith
theorem potential_UV_bound {x:ℝ} (p:0<x) (h:x≤1/2):V x≤24/x^2:=by
  have s:=(inverse_spec p).1
  have e:x≤2*σ x:=by linarith [inverse_lower p h]
  have v:=pow_le_pow_left₀ p.le e 2
  apply (pot_upper s).trans
  apply (div_le_div_iff₀ (pow_pos s.1 2) (pow_pos p 2)).mpr
  nlinarith
theorem potential_far_bound {a x:ℝ} (ha:0<a) (h:a≤x):V x≤6/(σ a)^2:=by
  have p:=ha.trans_le h
  have S:σ a≤σ x:=inverse_strict.monotoneOn ha p h
  apply (pot_upper (inverse_spec p).1).trans
  exact div_le_div_of_nonneg_left (by norm_num) (pow_pos (inverse_spec ha).1.1 _) (pow_le_pow_left₀ (inverse_spec ha).1.1.le S 2)
theorem potential_contAt {x:ℝ} (h:0<x):ContinuousAt V x:=by
  have p:=(inverse_spec h).1
  have A:ContinuousAt σ x:=(dσ h).continuousAt
  have F:ContinuousAt (fun t=>black (σ t)) x:=continuousAt_const.sub (A.pow 4)
  unfold V pot
  exact ((continuousAt_const.mul F).mul (continuousAt_const.add (continuousAt_const.mul (A.pow 4)))).div
    (continuousAt_const.mul (A.pow 2)) (mul_ne_zero (by norm_num) (pow_ne_zero _ p.1.ne'))
structure Mode (ω:ℂ) where
  ψ:ℝ→ℂ
  p:ℝ→ℂ
  equation:∀x:ℝ,0<x→HasDerivAt ψ (p x) x ∧ HasDerivAt p (((V x:ℂ)-ω^2)*ψ x) x
  uv:∃C δ:ℝ,0<C ∧ 0<δ ∧ δ≤1/2 ∧ ∀x∈Ioo 0 δ,‖ψ x‖^2≤C*x^5 ∧ ‖p x‖^2≤C*x^3
  ir:∃C R:ℝ,0<C ∧ 1≤R ∧ ∀x∈Ioi R,‖ψ x‖^2≤C*Real.exp (-2*ω.im*x) ∧ ‖p x‖^2≤C*Real.exp (-2*ω.im*x)
-- UV bounds are the standard source-free s⁴ tensor branch in optical
-- variables ψ=s^{-3/2}φ; IR bounds are the damped future ingoing branch.
def normField {ω:ℂ} (M:Mode ω) (x:ℝ):ℝ:=‖M.ψ x‖^2
def normMom {ω:ℂ} (M:Mode ω) (x:ℝ):ℝ:=‖M.p x‖^2
def normPot {ω:ℂ} (M:Mode ω) (x:ℝ):ℝ:=V x*normField M x
theorem optical_cont {ω:ℂ} (M:Mode ω):ContinuousOn M.ψ (Ioi (0:ℝ)) ∧ ContinuousOn M.p (Ioi (0:ℝ)):=
  ⟨fun x h=>((M.equation x h).1).continuousAt.continuousWithinAt,fun x h=>((M.equation x h).2).continuousAt.continuousWithinAt⟩
theorem energy_cont {ω:ℂ} (M:Mode ω):ContinuousOn (normField M) (Ioi (0:ℝ)) ∧ ContinuousOn (normMom M) (Ioi (0:ℝ)) ∧ ContinuousOn (normPot M) (Ioi (0:ℝ)):=by
  have A:=((optical_cont M).1.norm.pow 2)
  have B:=((optical_cont M).2.norm.pow 2)
  have C:ContinuousOn V (Ioi (0:ℝ)):=fun x h=>(potential_contAt h).continuousWithinAt
  exact ⟨A,B,C.mul A⟩
#print axioms potential_UV_bound
#print axioms potential_far_bound
end AdS5CFT4.Gauge.ShearSpectral.Stability

