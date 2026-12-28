import AdS5CFT4.Localization.WilsonBoundarySGAsymptote
import AdS5CFT4.Localization.WilsonBoundaryPhysicalPhase
/-! Stationary-soliton delay and its physical phase: the original
conformal (constant E-density) vs chain (constant J-density)
coordinate convention in Hofman–Maldacena hep-th/0604135
Eq.3.33, specialized second momentum π, supplies the explicit
conformal term −4gp. The actual conformal phase derivative then
equals the independently derived SG delay, and after that named
gauge conversion the stationary piece equals the independently
measured boundary-dressing inverse phase. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.WilsonBoundarySG

def sh(p:ℝ):ℝ:=Real.sin (p/2)
def ch(p:ℝ):ℝ:=Real.cos (p/2)
def chainEnergy(g p:ℝ):ℝ:=4*g*sh p
def spinPhase(g p:ℝ):ℝ:= -4*g*ch p*Real.log (K (sh p))
def confPhase(g p:ℝ):ℝ:=spinPhase g p-4*g*p
def spinNormalized(p:ℝ):ℝ:= -4*ch p*Real.log (K (sh p))

lemma sh_bounds{p:ℝ}(P:p∈Ioo 0 π):0<sh p ∧ sh p<1:=by
  have U:0<p/2:=by linarith [P.1]
  have V:p/2<π/2:=by linarith [P.2]
  have C:0<Real.cos (p/2):=Real.cos_pos_of_mem_Ioo ⟨by linarith [P.1,Real.pi_pos],V⟩
  unfold sh
  constructor
  · exact Real.sin_pos_of_pos_of_lt_pi U (V.trans (by linarith [Real.pi_pos]))
  · nlinarith [Real.sin_sq_add_cos_sq (p/2),sq_pos_of_pos C,Real.sin_le_one (p/2)]
lemma ch_pos{p:ℝ}(P:p∈Ioo 0 π):0<ch p:=Real.cos_pos_of_mem_Ioo ⟨by linarith [P.1,Real.pi_pos],by linarith [P.2]⟩
lemma half_sq(p:ℝ):sh p^2+ch p^2=1:=Real.sin_sq_add_cos_sq _
lemma sh_D(p:ℝ):HasDerivAt sh (ch p/2) p:=by
  unfold sh ch
  convert ((hasDerivAt_id' p).div_const 2).sin using 1 <;>ring
lemma ch_D(p:ℝ):HasDerivAt ch (-sh p/2) p:=by
  unfold sh ch
  convert ((hasDerivAt_id' p).div_const 2).cos using 1 <;>ring

lemma logK_D{p:ℝ}(P:p∈Ioo 0 π):
    HasDerivAt (fun p=>Real.log (K (sh p))) (-(ch p)⁻¹) p:=by
  have S:=sh_bounds P
  have C:=ch_pos P
  have U:0<1+sh p:=by linarith [S.1]
  have V:0<1-sh p:=sub_pos.2 S.2
  have H:=((sh_D p).neg.const_add 1).div ((sh_D p).const_add 1) U.ne'
  have J:=H.log (K_pos S.1 S.2).ne'
  convert J using 1
  · funext x;unfold K;simp only [Pi.div_apply] <;> congr 1 <;> ring
  · simp only [Pi.neg_apply,Pi.div_apply,←sub_eq_add_neg]
    field_simp [U.ne',V.ne',C.ne']
    nlinarith [half_sq p]

lemma spinPhase_D(g:ℝ){p:ℝ}(P:p∈Ioo 0 π):
    HasDerivAt (spinPhase g) (2*g*sh p*Real.log (K (sh p))+4*g) p:=by
  have C:=ch_pos P
  have H:=((ch_D p).mul (logK_D P)).const_mul (-4*g)
  convert H using 1
  · funext v;unfold spinPhase;simp only [Pi.mul_apply];ring
  · field_simp [C.ne']
    ring

lemma confPhase_D(g:ℝ){p:ℝ}(P:p∈Ioo 0 π):
    HasDerivAt (confPhase g) (2*g*sh p*Real.log (K (sh p))) p:=by
  have H:HasDerivAt (fun p:ℝ=>4*g*p) (4*g) p:=by simpa using (hasDerivAt_id' p).const_mul (4*g)
  have J:=(spinPhase_D g P).sub H
  convert J using 1
  · funext x;unfold confPhase;simp only [Pi.sub_apply] <;> ring
  · ring

lemma energy_D(g p:ℝ):HasDerivAt (chainEnergy g) (2*g*ch p) p:=by
  convert (sh_D p).const_mul (4*g) using 1
  · rfl
  · ring

lemma speed_half{p:ℝ}(P:p∈Ioo 0 π):speed (sh p)=ch p:=by
  have S:=sh_bounds P
  have C:=ch_pos P
  apply (sq_eq_sq₀ (speed_pos S.1 S.2).le C.le).1
  rw [speed_sq S.1 S.2]
  nlinarith [half_sq p]

theorem conf_phase_matches_delay{g p:ℝ}(G:0<g)(P:p∈Ioo 0 π):
    deriv (confPhase g) p/deriv (chainEnergy g) p=stationaryDelay (sh p):=by
  rw [(confPhase_D g P).deriv,(energy_D g p).deriv]
  unfold stationaryDelay
  rw [speed_half P]
  field_simp [G.ne',(ch_pos P).ne']

lemma gauge_change(g p:ℝ):confPhase g p+4*g*p=spinPhase g p:=by unfold confPhase;ring

theorem actual_stationary_inverse_phase{s:ℝ}(A:s∈Ioo 0 (1/4)):
    Tendsto (fun g=> -(BoundaryDressing.pPhase g s/g)) atTop
      (𝓝 (spinNormalized (2*BoundaryDressing.angle s))):=by
  have H:=(BoundaryDressing.actual_physical_strong A).neg
  unfold spinNormalized ch sh
  rw [show 2*BoundaryDressing.angle s/2=BoundaryDressing.angle s by ring]
  unfold K
  convert H using 1
  ring

#print axioms conf_phase_matches_delay
#print axioms actual_stationary_inverse_phase
end AdS5CFT4.Localization.WilsonBoundarySG
