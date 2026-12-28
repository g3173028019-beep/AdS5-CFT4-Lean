import AdS5CFT4.Moduli.GlobalKGChart
import AdS5CFT4.Moduli.GlobalKGPolynomial
/-! Actual radial Klein–Gordon divergence in the compact chart,
and normalized Jacobi mode solutions. Frequency w is dimensionless
global frequency (physical w/L). m²L²=Δ(Δ−4), angular scalar
eigenvalue −ℓ(ℓ+2) on unit S³. Angular harmonic construction and
dimension are separate; the present scalar divergence reduction
is valid for every smooth radial jet without fitting an oscillator. -/
noncomputable section
namespace AdS5CFT4.Moduli.GlobalKG
open Real Filter Set Polynomial
open scoped Topology Polynomial
open AdS4CFT3.GlobalSpectrum (prefactor logPrefactor logPrefactorDeriv
  prefactor_hasDerivAt logPrefactor_hasDerivAt)

def radialJet(Δ w:ℝ)(l:ℕ)(x u du ddu:ℝ):ℝ:=
  4*x*(1-x)*ddu+(8-4*x)*du+
    (w^2-(l:ℝ)*(l+2)/x-Δ*(Δ-4)/(1-x))*u

/-- Literal scalar radial divergence plus time and angular eigen-jets.
The factor current=√|g|g^{xx} is computed from the original metric. -/
def separatedKG(L Δ w:ℝ)(l:ℕ)(u:ℝ→ℝ)(x:ℝ):ℝ:=
  deriv (fun t=>radialCurrentCoeff L t*deriv u t) x/volume L x+
    (inverseDiag L x 0*(-w^2)+inverseDiag L x 2*(-(l:ℝ)*(l+2))-
      Δ*(Δ-4)/L^2)*u x

theorem actual_radial_current_derivative {L x:ℝ}(lp:0<L)(xp:0<x)(xh:x<1):
    HasDerivAt (radialCurrentCoeff L) (2*L^3*x*(2-x)/(1-x)^2) x:=by
  have h:=(((hasDerivAt_id x).pow 2).div ((hasDerivAt_const x 1).sub (hasDerivAt_id x))
    (sub_pos.mpr xh).ne').const_mul (2*L^3)
  have h':HasDerivAt (fun t:ℝ=>2*L^3*t^2/(1-t)) (2*L^3*x*(2-x)/(1-x)^2) x:=by
    convert h using 1 <;> simp [Pi.sub_apply,Pi.pow_apply] <;>
      field_simp [(sub_pos.mpr xh).ne'] <;>ring
  apply h'.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (show x∈Ioo (0:ℝ) 1 from ⟨xp,xh⟩)] with y hy
  exact radial_current_actual lp hy.1 hy.2

theorem actual_KG_reduction {L x:ℝ}(lp:0<L)(xp:0<x)(xh:x<1)(Δ w:ℝ)(l:ℕ)
    {u:ℝ→ℝ}{du ddu:ℝ}(h:HasDerivAt u du x)(hh:HasDerivAt (deriv u) ddu x):
    separatedKG L Δ w l u x=(1-x)/L^2*radialJet Δ w l x (u x) du ddu:=by
  have d:=((actual_radial_current_derivative lp xp xh).mul hh).deriv
  change deriv (fun t=>radialCurrentCoeff L t*deriv u t) x=_ at d
  unfold separatedKG
  rw [d,h.deriv,radial_current_actual lp xp xh]
  unfold volume radialJet
  norm_num [inverseDiag,Pi.mul_apply]
  field_simp [lp.ne',xp.ne',(sub_pos.mpr xh).ne']
  <;>ring

theorem global_time_oscillation(w t:ℝ):
    deriv (deriv (fun s:ℝ=>cos (w*s))) t= -w^2*cos (w*t):=by
  have h(s:ℝ):deriv (fun s:ℝ=>cos (w*s)) s= -w*sin (w*s):=by
    have d:=((hasDerivAt_id s).const_mul w).cos
    convert d.deriv using 1 <;> simp <;>ring
  rw [funext h]
  have d:HasDerivAt (fun s:ℝ=> -w*sin (w*s)) (-w^2*cos (w*t)) t:=by
    convert (((hasDerivAt_id t).const_mul w).sin.const_mul (-w)) using 1 <;> simp only [id_eq,mul_one] <;>ring
  exact d.deriv

theorem radial_conjugacy (Δ w:ℝ)(l:ℕ)(x f df ddf:ℝ)(hx:x≠0)(hy:1-x≠0):
    radialJet Δ w l x f (df+logPrefactor Δ l x*f)
      (ddf+2*logPrefactor Δ l x*df+
        (logPrefactor Δ l x^2+logPrefactorDeriv Δ l x)*f)=
      4*(x*(1-x)*ddf+((l:ℝ)+2-((l:ℝ)+Δ+1)*x)*df+
        (w^2-(Δ+l)^2)/4*f):=by
  unfold radialJet logPrefactor logPrefactorDeriv
  field_simp [hx,hy]
  <;>ring

def mode(Δ:ℝ)(l n:ℕ)(x:ℝ):ℝ:=prefactor Δ l x*(poly Δ l n).eval x

def modeD(Δ:ℝ)(l n:ℕ)(x:ℝ):ℝ:=
  prefactor Δ l x*((poly Δ l n).derivative.eval x+logPrefactor Δ l x*(poly Δ l n).eval x)

def modeDD(Δ:ℝ)(l n:ℕ)(x:ℝ):ℝ:=
  prefactor Δ l x*((poly Δ l n).derivative.derivative.eval x+
    2*logPrefactor Δ l x*(poly Δ l n).derivative.eval x+
    (logPrefactor Δ l x^2+logPrefactorDeriv Δ l x)*(poly Δ l n).eval x)

theorem actual_mode_first (Δ:ℝ)(l n:ℕ){x:ℝ}(xp:0<x)(xh:x<1):
    HasDerivAt (mode Δ l n) (modeD Δ l n x) x:=by
  have h:=(prefactor_hasDerivAt Δ l xp xh).mul ((poly Δ l n).hasDerivAt x)
  convert h using 1
  · rfl
  · unfold modeD;ring

theorem actual_mode_second (Δ:ℝ)(l n:ℕ){x:ℝ}(xp:0<x)(xh:x<1):
    HasDerivAt (deriv (mode Δ l n)) (modeDD Δ l n x) x:=by
  have hp:=prefactor_hasDerivAt Δ l xp xh
  have hl:=logPrefactor_hasDerivAt Δ l xp.ne' (sub_pos.mpr xh).ne'
  have a:=(poly Δ l n).hasDerivAt x
  have b:=(poly Δ l n).derivative.hasDerivAt x
  have d:=hp.mul (b.add (hl.mul a))
  have e:HasDerivAt (modeD Δ l n) (modeDD Δ l n x) x:=by
    convert d using 1
    · rfl
    · unfold modeDD; simp only [Pi.add_apply,Pi.mul_apply];ring
  apply e.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (show x∈Ioo (0:ℝ) 1 from ⟨xp,xh⟩)] with y hy
  exact (actual_mode_first Δ l n hy.1 hy.2).deriv

theorem physical_mode_radial (Δ:ℝ)(l n:ℕ){x:ℝ}(xp:0<x)(xh:x<1):
    radialJet Δ (omega Δ l n) l x (mode Δ l n x) (modeD Δ l n x) (modeDD Δ l n x)=0:=by
  unfold mode modeD modeDD
  let P:=poly Δ l n
  let p:=prefactor Δ l x
  let w:=omega Δ l n
  have h:=radial_conjugacy Δ w l x (P.eval x) (P.derivative.eval x)
    (P.derivative.derivative.eval x) xp.ne' (sub_pos.mpr xh).ne'
  have a:(w^2-(Δ+l)^2)/4=eigen Δ l n:=by unfold w omega eigen;ring
  calc
    _=p*radialJet Δ w l x (P.eval x) (P.derivative.eval x+logPrefactor Δ l x*P.eval x)
      (P.derivative.derivative.eval x+
      2*logPrefactor Δ l x*P.derivative.eval x+
      (logPrefactor Δ l x^2+logPrefactorDeriv Δ l x)*P.eval x):=by unfold radialJet p P w;ring
    _=_:=by rw [h,a];change p*(4*(x*(1-x)*_+_+_))=0
            rw [jacobi_actual_eval Δ l n x];ring

/-- Actual separated Klein–Gordon equation, not merely the hypergeometric
model. No assertion that the polynomial found is every possible global
(nonstandard boundary-condition) solution. -/
theorem physical_normal_modes {L x:ℝ}(lp:0<L)(xp:0<x)(xh:x<1)(Δ:ℝ)(l n:ℕ):
    separatedKG L Δ (omega Δ l n) l (mode Δ l n) x=0:=by
  rw [actual_KG_reduction lp xp xh Δ (omega Δ l n) l
    (actual_mode_first Δ l n xp xh) (actual_mode_second Δ l n xp xh),
    physical_mode_radial Δ l n xp xh,mul_zero]

#print axioms actual_KG_reduction
#print axioms physical_normal_modes
end AdS5CFT4.Moduli.GlobalKG
