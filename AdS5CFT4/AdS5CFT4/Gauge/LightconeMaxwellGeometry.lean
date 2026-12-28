import AdS5CFT4.Gauge.RMaxwell
import AdS5CFT4.Gauge.SKShearStatic
/-! Actual transverse finite-momentum Maxwell field on neutral AdS5 black
brane. Independent original two-form includes F_zx, absent at k=0.
Use true t=v−r* map, not an assumed static equation. On the physical
Lightcone k=ω the optical potential simplifies but not to the k=0
operator. -/
noncomputable section
namespace AdS5CFT4.Gauge.Lightcone
open AdS5CFT4.Gauge.HotShear AdS5CFT4.Gauge.RCurrent
open AdS5CFT4.Moduli.Black AdS5CFT4.Moduli.Black.Ix Complex
open scoped Topology

def waveTwo(a b c:ℂ)(i j:Ix):ℂ:=RCurrent.two 0 b a i j+
  (if i=x 2 ∧ j=x 0 then c else if i=x 0 ∧ j=x 2 then -c else 0)
def originalDensity(L g2 r F:ℝ)(a b c:ℂ)(i j:Ix):ℂ:=
  ((Real.sqrt (-((HotShear.metricBlock (braneJet L r F)).det))/g2:ℝ):ℂ)*
    sigma5 (fun k=>sigma5 fun l=>(inverse L r F i k:ℂ)*(inverse L r F j l:ℂ)*waveTwo a b c k l)

theorem true_EF_rows {L r:ℝ}(lp:0<L)(rp:0<r)(F g2:ℝ)(a b c:ℂ):
    originalDensity L g2 r F a b c .v (.x 0)=((r/L/g2:ℝ):ℂ)*b ∧
    originalDensity L g2 r F a b c .r (.x 0)=((r/L/g2:ℝ):ℂ)*(a+(F:ℂ)*b) ∧
    originalDensity L g2 r F a b c (.x 2) (.x 0)=((L/r/g2:ℝ):ℂ)*c:=by
  have V:=HotShear.volume_det (braneJet L r F) lp rp
  change Real.sqrt (-((HotShear.metricBlock (braneJet L r F)).det))=(r/L)^3 at V
  refine ⟨?_,?_,?_⟩ <;> norm_num [originalDensity,V,sigma5,inverse,waveTwo,two,Fin.sum_univ_three] <;>
    push_cast <;>field_simp [Complex.ofReal_ne_zero.mpr lp.ne',Complex.ofReal_ne_zero.mpr rp.ne'] <;>ring

theorem true_static_rows {L H r:ℝ}(lp:0<L)(hp:0<H)(hr:H<r)(g2:ℝ)(a b c:ℂ):
    let F:=lapse L H r
    let bEF:=b-a/(F:ℂ)
    originalDensity L g2 r F a bEF c .r (.x 0)=((r/L/g2:ℝ):ℂ)*(F:ℂ)*b ∧
    originalDensity L g2 r F a bEF c .v (.x 0)-
      ((deriv (SKShear.rstar L H) r:ℝ):ℂ)*originalDensity L g2 r F a bEF c .r (.x 0)=
        -((r/L/g2/F:ℝ):ℂ)*a ∧
    originalDensity L g2 r F a bEF c (.x 2) (.x 0)=((L/r/g2:ℝ):ℂ)*c:=by
  dsimp
  have V:=true_EF_rows lp (hp.trans hr) (lapse L H r) g2 a (b-a/(lapse L H r:ℂ)) c
  have F:=Complex.ofReal_ne_zero.mpr (SKShear.lapse_pos lp hp hr).ne'
  rw [V.1,V.2.1,V.2.2,(SKShear.rstar_diff lp hp hr).deriv]
  push_cast
  refine ⟨?_,?_,rfl⟩ <;>field_simp [F] <;>ring

def compact(H r:ℝ):ℝ:=(H/r)^2
def compactF(u:ℂ):ℂ:=1-u^2
def dimFreq(L H ω:ℝ):ℝ:=ω*L^2/(2*H)

theorem compact_jet {H r:ℝ}(rp:0<r):
    HasDerivAt (compact H) (-2*compact H r/r) r:=by
  unfold compact
  have A:HasDerivAt (fun r:ℝ=>H/r) (-H/r^2) r:=by
    apply ((hasDerivAt_const r H).fun_div (hasDerivAt_id' r) rp.ne').congr_deriv
    simp
  apply (A.pow 2).congr_deriv
  simp;ring

theorem physical_radial_flux {L H r:ℝ}(lp:0<L)(hp:0<H)(rp:0<r)(g2:ℝ)(d:ℂ):
    ((r/L/g2:ℝ):ℂ)*(lapse L H r:ℂ)*((-2*compact H r/r:ℝ):ℂ)*d=
      -((2*H^2/(g2*L^3):ℝ):ℂ)*compactF (compact H r)*d:=by
  by_cases gz:g2=0
  · simp [gz]
  unfold lapse compact compactF
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr lp.ne',Complex.ofReal_ne_zero.mpr rp.ne',Complex.ofReal_ne_zero.mpr gz]

theorem lightlike_weight {L H r:ℝ}(lp:0<L)(hp:0<H)(hr:H<r)(g2 ω:ℝ):
    r/(L*g2*lapse L H r)*ω^2-L/(g2*r)*ω^2=
      4*H^2*compact H r/(g2*L^3*r)*(dimFreq L H ω)^2*compact H r/(1-(compact H r)^2):=by
  have rp:=hp.trans hr
  have F:=SKShear.lapse_pos lp hp hr
  have U:compact H r<1:=by unfold compact;have A:=div_lt_one rp |>.mpr hr;have B:=div_pos hp rp;nlinarith
  have U0:0<compact H r:=by unfold compact;positivity
  have C:1-(compact H r)^2≠0:=by nlinarith [mul_pos (sub_pos.mpr U) U0]
  by_cases gz:g2=0
  · simp [gz]
  unfold compact dimFreq lapse
  have S:r^2-H^4/r^2≠0:=by
    intro z
    unfold lapse at F;rw [z,zero_div] at F;exact lt_irrefl _ F
  have D:r^4-H^4≠0:=sub_ne_zero.mpr (ne_of_gt (pow_lt_pow_left₀ hr hp.le (by decide : 4≠0)))
  field_simp [lp.ne',hp.ne',rp.ne',gz,S,C,D] <;>ring

#print axioms true_EF_rows
#print axioms true_static_rows
#print axioms physical_radial_flux
#print axioms lightlike_weight
end AdS5CFT4.Gauge.Lightcone
