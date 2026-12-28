import AdS5CFT4.Gauge.SKShearKruskal
import AdS5CFT4.Gauge.HotShearViscosity
/-! Convert the actual ingoing EF solution into static time before taking
its outgoing complex conjugate. Canonical current is unchanged by the
frequency dependent time change. No spurious conjugation of an EF mode
at fixed real frequency. -/
noncomputable section
namespace AdS5CFT4.Gauge.SKShear
open AdS5CFT4.Gauge.HotShear AdS5CFT4.Gauge.ShearVolterra
open AdS5CFT4.Moduli.Black
open Complex
open scoped ComplexConjugate

theorem lapse_pos {L H r:ℝ}(Lp:0<L)(Hp:0<H)(hp:H<r):0<lapse L H r:=by
  have hr:0<r:=lt_trans Hp hp
  have h4:H^4<r^4:=pow_lt_pow_left₀ hp Hp.le (by decide)
  unfold lapse
  apply div_pos _ (sq_pos_of_pos Lp)
  rw [sub_pos,div_lt_iff₀ (sq_pos_of_pos hr)]
  nlinarith

theorem rstar_diff {L H r:ℝ}(Lp:0<L)(Hp:0<H)(hp:H<r):
    HasDerivAt (rstar L H) (1/lapse L H r) r:=by
  have hr:0<r:=lt_trans Hp hp
  have D:HasDerivAt (fun s:ℝ=>s/H) (1/H) r:=by
    simpa using (hasDerivAt_id r).div_const H
  have R:1<r/H:=(lt_div_iff₀ Hp).mpr (by simpa using hp)
  have P:((L^2/H)*(1/Chaos.modF (r/H)* (1/H)))=1/lapse L H r:=by
    have E:lapse L H r=H^2/L^2*Chaos.modF (r/H):=by
      unfold Chaos.modF lapse
      field_simp [Lp.ne',Hp.ne',hr.ne'] <;> ring
    have F:Chaos.modF (r/H)≠0:=by
      intro f; have x:=lapse_pos Lp Hp hp;rw [E,f,mul_zero] at x;exact lt_irrefl _ x
    rw [E];field_simp [Lp.ne',Hp.ne',F] <;> ring
  have T:=((Chaos.tortoise_deriv R).comp r D).const_mul (L^2/H)
  exact T.congr_deriv P

def phase(L H ω r:ℝ):ℂ:=Complex.exp (fourier ω*(rstar L H r:ℂ))
def staticProfile(L H ω r:ℝ):ℂ:=phase L H ω r*radialProfile L H ω r

theorem phase_nonzero(L H ω r:ℝ):phase L H ω r≠0:=Complex.exp_ne_zero _

theorem phase_diff {L H ω r:ℝ}(Lp:0<L)(Hp:0<H)(hp:H<r):
    HasDerivAt (phase L H ω) (phase L H ω r*fourier ω/(lapse L H r:ℂ)) r:=by
  have A:=((rstar_diff Lp Hp hp).ofReal_comp.const_mul (fourier ω)).cexp
  apply A.congr_deriv
  unfold phase
  push_cast
  ring

theorem radial_diff (L H ω r:ℝ)(hr:r≠0):HasDerivAt (radialProfile L H ω)
    ((-H/r^2:ℝ) • liftSlope (freq L H ω) (H/r)) r:=by
  have ds : HasDerivAt (fun r : ℝ => H/r) (-H/r^2) r := by
    apply ((hasDerivAt_const r H).fun_div (hasDerivAt_id r) hr).congr_deriv
    simp
  exact (profile_deriv (freq L H ω) (H/r)).scomp r ds

theorem static_diff {L H ω r:ℝ}(Lp:0<L)(Hp:0<H)(hp:H<r):
    HasDerivAt (staticProfile L H ω)
      (phase L H ω r*(deriv (radialProfile L H ω) r+
        fourier ω*radialProfile L H ω r/(lapse L H r:ℂ))) r:=by
  have F:=phase_diff (ω:=ω) Lp Hp hp
  have R:=radial_diff L H ω r (lt_trans Hp hp).ne'
  have A:=F.mul R
  apply A.congr_deriv
  rw [R.deriv]
  ring

theorem static_momentum {L H ω r:ℝ}(Lp:0<L)(Hp:0<H)(hp:H<r):
    (lapse L H r:ℂ)*deriv (staticProfile L H ω) r=
      phase L H ω r*((lapse L H r:ℂ)*deriv (radialProfile L H ω) r+
        fourier ω*radialProfile L H ω r):=by
  rw [(static_diff (ω:=ω) Lp Hp hp).deriv]
  field_simp [Complex.ofReal_ne_zero.mpr (lapse_pos Lp Hp hp).ne']

def inProfile(L H ω b r:ℝ):ℂ:=staticProfile L H ω r/staticProfile L H ω b
def outProfile(L H ω b r:ℝ):ℂ:=conj (inProfile L H ω b r)
def canonical (L H G r:ℝ)(f:ℝ→ℂ):ℂ:=
  ((area L r*lapse L H r/(16*Real.pi*G):ℝ):ℂ)*deriv f r

theorem nonzero_cutoff {L H ω x:ℝ}(Hp:0<H)(hx:0<x)(h1:x<1)
    (small:‖freq L H ω‖<1/4):staticProfile L H ω (H/x)≠0:=by
  have E:H/(H/x)=x:=by field_simp [Hp.ne',hx.ne']
  unfold staticProfile radialProfile
  rw [E]
  apply mul_ne_zero (phase_nonzero _ _ _ _)
  have b:=profile_bound (freq L H ω) ⟨x,hx.le,h1.le⟩
  change ‖profile (freq L H ω) x-1‖≤2*‖freq L H ω‖ at b
  intro e;rw [e] at b;norm_num at b;linarith

theorem normalized_inputs {L H ω b:ℝ}(nz:staticProfile L H ω b≠0):
    inProfile L H ω b b=1 ∧ outProfile L H ω b b=1:=by
  have A:inProfile L H ω b b=1:=div_self nz
  exact ⟨A,by simp [outProfile,A]⟩

theorem normalized_differentiable {L H ω b r:ℝ}(Lp:0<L)(Hp:0<H)(hr:H<r):
    DifferentiableAt ℝ (inProfile L H ω b) r ∧ DifferentiableAt ℝ (outProfile L H ω b) r:=by
  have D:=((static_diff (ω:=ω) Lp Hp hr).div_const (staticProfile L H ω b))
  exact ⟨D.differentiableAt,
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r D).differentiableAt⟩

theorem canonical_in {L H G ω x:ℝ}(Lp:0<L)(Hp:0<H)(hx:0<x)(h1:x<1)
    (small:‖freq L H ω‖<1/4):
    canonical L H G (H/x) (inProfile L H ω (H/x))=responseAt L H G ω x:=by
  have hr:H<H/x:=(lt_div_iff₀ hx).mpr (by nlinarith [mul_pos Hp (sub_pos.mpr h1)])
  have E:H/(H/x)=x:=by field_simp [Hp.ne',hx.ne']
  rw [canonical,show deriv (inProfile L H ω (H/x)) (H/x)=
      deriv (staticProfile L H ω) (H/x)/staticProfile L H ω (H/x) by
    exact ((static_diff (ω:=ω) Lp Hp hr).div_const (staticProfile L H ω (H/x))).deriv.trans
      (by rw [(static_diff (ω:=ω) Lp Hp hr).deriv])]
  unfold responseAt momentumAt
  push_cast
  rw [show (area L (H/x):ℂ)*(lapse L H (H/x):ℂ)/(16*(Real.pi:ℂ)*G)*
      (deriv (staticProfile L H ω) (H/x)/staticProfile L H ω (H/x))=
        (area L (H/x):ℂ)*((lapse L H (H/x):ℂ)*deriv (staticProfile L H ω) (H/x))/
          (16*(Real.pi:ℂ)*G)/staticProfile L H ω (H/x) by ring,
    static_momentum Lp Hp hr]
  unfold staticProfile
  have P:=phase_nonzero L H ω (H/x)
  rw [radialProfile,E]
  field_simp [P] <;> ring

theorem canonical_out {L H G ω b r:ℝ}(Lp:0<L)(Hp:0<H)(hr:H<r):
    canonical L H G r (outProfile L H ω b)=conj (canonical L H G r (inProfile L H ω b)):=by
  have d:HasDerivAt (inProfile L H ω b) (deriv (inProfile L H ω b) r) r:=
    ((normalized_differentiable (ω:=ω) (b:=b) Lp Hp hr).1).hasDerivAt
  have C:HasDerivAt (outProfile L H ω b) (conj (deriv (inProfile L H ω b) r)) r:=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r d
  rw [canonical,C.deriv,canonical,map_mul,Complex.conj_ofReal]

#print axioms static_momentum
#print axioms canonical_in
#print axioms canonical_out
end AdS5CFT4.Gauge.SKShear
