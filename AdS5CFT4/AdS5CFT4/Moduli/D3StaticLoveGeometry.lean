import AdS5CFT4.Moduli.D3FullBlackDirectMetric
import AdS5CFT4.Moduli.D3PartialWave
/-! Static minimally coupled ten-dimensional scalar (e.g. linearized
dilaton at constant axio-dilaton, vanishing three-forms) on the
genuine full asymptotically flat nonextremal D3. The angular
harmonic eigenvalue is the actual S5 one previously proved.
No black-brane near-throat truncation is made. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3.StaticLove
open Real Matrix VolumeWarp
open Localized Ix
open scoped BigOperators

def entry(H f r:ℝ)(i:Fin 10):ℝ:=
    if i=0 then -f/(sqrt H) else if i.val<4 then (sqrt H)⁻¹
      else if i.val=4 then sqrt H/f else sqrt H*r^2
def metric(H f r:ℝ):Matrix (Fin 10) (Fin 10) ℝ:=diagonal (entry H f r)
def actualMetric(C B r:ℝ):Matrix (Fin 10) (Fin 10) ℝ:=metric (H C r) (blackf B r) r
def density(H f r:ℝ):ℝ:=sqrt |(metric H f r).det|

theorem actual_time_entry {L C B r:ℝ}(lp:0<L)(cp:0<C)(rp:0<r)(h:B<r^4):
    entry (H C r) (blackf B r) r 0= -E (directWarp L C B r (x 0)):=by
  rw [external_E_exact lp cp rp h]
  norm_num [entry]
  ring

theorem actual_flat_entry {L C B r:ℝ}(lp:0<L)(cp:0<C)(rp:0<r)(h:B<r^4)
    (i:Fin 4)(hn:i≠0):
    entry (H C r) (blackf B r) r (Fin.castLE (by decide : 4≤10) i)=E (directWarp L C B r (x i)):=by
  rw [external_E_exact lp cp rp h,if_neg hn]
  have H0 : Fin.castLE (by decide : 4≤10) i≠0:=by
    intro E;apply hn;apply Fin.ext;exact congrArg (fun j:Fin 10=>j.val) E
  simp [entry,H0,i.isLt]

theorem actual_radial_entry {L C B r:ℝ}(lp:0<L)(cp:0<C)(rp:0<r)(h:B<r^4):
    entry (H C r) (blackf B r) r 4=E (directWarp L C B r Ix.r):=by
  rw [radial_E_exact lp cp rp h]
  norm_num [entry]

theorem actual_angular_entry {L C B r:ℝ}(lp:0<L)(cp:0<C)(rp:0<r)(i:Fin 5)
    (j:Fin 10)(hj:5≤j.val):
    entry (H C r) (blackf B r) r j=E (directWarp L C B r (s i)):=by
  rw [sphere_E_exact lp cp rp]
  have h0:j≠0:=by intro e;subst j;norm_num at hj
  simp [entry,h0,show ¬j.val<4 by omega,show j.val≠4 by omega,mul_comm]

theorem actual_volume {h f r:ℝ}(hp:0<h)(fp:0<f)(rp:0<r):
    (metric h f r).det= -h*r^10 ∧ density h f r=r^5*sqrt h:=by
  have w:0<sqrt h:=sqrt_pos.mpr hp
  have d:(metric h f r).det= -h*r^10:=by
    unfold metric
    rw [Matrix.det_diagonal]
    norm_num [Fin.prod_univ_succ,entry]
    calc
      _=sqrt h^2*(-r^10):=by field_simp [w.ne',fp.ne'] <;>ring
      _=_:=by rw [sq_sqrt hp.le];ring
  refine ⟨d,?_⟩
  rw [density,d,abs_mul,abs_neg,abs_of_pos hp,abs_of_nonneg (pow_nonneg rp.le _),
    sqrt_mul hp.le,show r^10=(r^5)^2 by ring,sqrt_sq (pow_nonneg rp.le _)]
  ring

theorem actual_kinetic_weights {h f r:ℝ}(hp:0<h)(fp:0<f)(rp:0<r)(i:Fin 10)(hi:5 ≤ i.val):
    density h f r*(entry h f r 4)⁻¹=r^5*f ∧
    density h f r*(entry h f r i)⁻¹=r^3 :=by
  rw [(actual_volume hp fp rp).2]
  have h0:i≠0:=by intro e;subst i;norm_num at hi
  constructor
  · norm_num [entry]
    field_simp [(sqrt_pos.mpr hp).ne']
  · simp [entry,h0,show ¬i.val<4 by omega,show i.val≠4 by omega]
    field_simp [(sqrt_pos.mpr hp).ne',rp.ne']

def p(B r:ℝ):ℝ:=r^5-B*r
theorem radial_weight {B r:ℝ}(rp:0<r):r^5*blackf B r=p B r:=by
  unfold blackf p
  field_simp [rp.ne']

def residual(ℓ:ℕ)(B:ℝ)(u:ℝ→ℂ)(r:ℝ):ℂ:=
    deriv (fun R=> (p B R:ℂ)*deriv u R) r-(ℓ:ℂ)*((ℓ:ℂ)+4)*(r:ℂ)^3*u r

theorem geometric_static_angular_separation
    (poly:EqualR.HopfWave.P)(y:EqualR.V)(F:Protected.ShapeTensor.Frame y)(ℓ:ℕ)
    (hom:poly.IsHomogeneous ℓ)(harm:Protected.KK.Polarization.lap poly=0)
    (B r:ℝ)(u:ℝ→ℂ):
    deriv (fun R=> (p B R:ℂ)*deriv u R) r*Protected.S5Spectral.evalReal poly y+
      (r:ℂ)^3*u r*Protected.S5Spectral.sphereRough poly y F=
        residual ℓ B u r*Protected.S5Spectral.evalReal poly y:=by
  rw [EqualR.HopfWave.geometric_Lap_all poly y F ℓ hom,harm]
  simp [residual,Protected.S5Spectral.evalReal]
  ring

#print axioms actual_time_entry
#print axioms actual_radial_entry
#print axioms actual_angular_entry
#print axioms actual_volume
#print axioms actual_kinetic_weights
#print axioms geometric_static_angular_separation
end AdS5CFT4.Moduli.FullBlackD3.StaticLove
