import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # D3 black-brane scalar gravitational master channel

Fourier convention exp(-iωt+ikz), u=(r_h/r)², w=ω/(2πT), q=k/(2πT).
Htt=h_tt/(A f), Htz=h_tz/A, Hzz=h_zz/A, Haa=(h_xx+h_yy)/A, A∝1/u.
This file verifies its diffeomorphism invariant, and transforms the ORIGINAL
Kovtun–Starinets five-dimensional Einstein master equation (4.35) to
the compact regular ingoing equation. The elimination of the remaining
Einstein equations into that input equation is separate.
Source: https://arxiv.org/abs/hep-th/0506184 -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound
open Complex Set Filter
open scoped Topology

def f (u : ℂ) := 1-u^2
def soundZ (w q u Htt Htz Hzz Haa : ℂ) :=
  4*w*q*Htz+2*w^2*Hzz+(q^2*(2-f u)-w^2)*Haa+2*q^2*f u*Htt

/-- Raw Lie derivative of the Schwarzschild brane's four tangential scalar
components. ξ indexes contravariant Fourier amplitudes; metric derivatives
are fed directly into the Lie derivative, before normalising components. -/
def lieScalar (A At Ap Atp ξu ξt ξz w q : ℂ) : Fin 4→ℂ :=
  ![Atp*ξu+2*At*(-I*w)*ξt, At*I*q*ξt+A*(-I*w)*ξz,
    Ap*ξu+2*A*I*q*ξz,2*Ap*ξu]

theorem sound_gauge {u A : ℂ} (hu : u≠0) (hf : f u≠0) (hA : A≠0)
    (ξu ξt ξz w q : ℂ) :
    let h:=lieScalar A (-A*f u) (-A/u) (A*f u/u+2*A*u) ξu ξt ξz w q
    soundZ w q u (h 0/(A*f u)) (h 1/A) (h 2/A) (h 3/A)=0 := by
  dsimp [lieScalar,soundZ];field_simp [hu,hf,hA];unfold f;ring

/-- Cleared Eq. (4.35) in Schwarzschild coordinates. z0,z1,z2 are actual
field, first and second radial derivatives when this form is evaluated. -/
def master (w q u z0 z1 z2 : ℂ) : ℂ :=
  u*(f u)^2*(3*w^2+q^2*(u^2-3))*z2-
  f u*(3*w^2*(1+u^2)+q^2*(2*u^2-3*u^4-3))*z1+
  (3*w^4+q^4*(3-4*u^2+u^4)+q^2*(4*u^5-4*u^3+4*u^2*w^2-6*w^2))*z0
def alpha (c : ℂ) := 3*c^2-1
def g (c u : ℂ) := 3*c^2+u^2-3
def n (c u : ℂ) := 3*c^2*(1+u^2)+2*u^2-3*u^4-3
def r (c u : ℂ) := 3*c^4+c^2*(u^4-6)+u^3*(c^2-1)+u^2*(3*c^4-2*c^2-1)+u*(3*c^4-6*c^2+3)+3

def regular (c q u y0 y1 y2 : ℂ) :=
  u*g c u*f u*y2+(2*I*c*q*u^2*g c u-n c u)*y1+
  (-4*u^3-4*I*c*q*u^3+q^2*r c u/(1+u))*y0
def ingLog (w u : ℂ) := I*w*u/f u
def ingLog' (w u : ℂ) := I*w*(1+u^2)/(f u)^2

/-- The ingoing branch multiplier is f^(-iw/2), with f positive on the open
real exterior. This uses ordinary derivatives of the actual branch. -/
def ing (w : ℂ) (u : ℝ) := Complex.exp ((-I*w/2)*(Real.log (1-u^2):ℂ))
theorem ing_deriv {u : ℝ} (hi : u∈Ioo (0:ℝ) 1) (w : ℂ) :
    HasDerivAt (ing w) (ing w u*ingLog w u) u := by
  have F : 0<1-u^2 := by nlinarith [hi.1,hi.2,mul_pos (sub_pos.mpr hi.2) (show 0<1+u by linarith [hi.1])]
  have d : HasDerivAt (fun t : ℝ=>1-t^2) (0-2*u^(2-1)*1) u :=
    (hasDerivAt_const u 1).sub ((hasDerivAt_id' u).pow 2)
  have b:= ((d.log F.ne').ofReal_comp).const_mul (-I*w/2)
  convert b.cexp using 1 <;> try rfl
  change ing w u * ingLog w u=_
  unfold ingLog ing f;push_cast;field_simp [show (1:ℂ)-(u:ℂ)^2≠0 by exact_mod_cast F.ne'];ring

theorem remove_ingoing {u : ℂ} (hf : f u≠0) (hp : 1+u≠0) (q c b y0 y1 y2 : ℂ) :
  master (c*q) q u (b*y0) (b*(y1+ingLog (c*q) u*y0))
    (b*(y2+2*ingLog (c*q) u*y1+(ingLog' (c*q) u+(ingLog (c*q) u)^2)*y0)) =
    b*q^2*f u*regular c q u y0 y1 y2 := by
  unfold master regular ingLog ingLog'
  field_simp [hf,hp];unfold f g n r;ring_nf;simp [I_sq] <;> ring

/-- Normalizable Y=u² y. The integrating multiplier is a=u³f/G² and never
uses a division by the speed-root polynomial 3c²−1. -/
def coefA (c u : ℂ) := u^3*f u/(g c u)^2
def coefAd (c u : ℂ) := ((3*u^2*f u-2*u^4)*g c u-4*u^4*f u)/(g c u)^3
def coefB (c q u : ℂ) := 2*I*c*q*u^4/(g c u)^2
def coefV (c q u : ℂ) := ((-4*alpha c+4*I*c*q*(alpha c-2))*u^3+q^2*u^2*r c u/(1+u))/(g c u)^3

theorem in_divergence {u c : ℂ} (hg : g c u≠0) (hp : 1+u≠0) (q y v d : ℂ) :
  regular c q u (u^2*y) (2*u*y+u^2*v) (2*y+4*u*v+u^2*d) =
    (g c u)^3*(coefA c u*d+coefAd c u*v+coefB c q u*v+coefV c q u*y) := by
  unfold regular coefA coefAd coefB coefV;field_simp [hg,hp];unfold g n r f alpha;ring

#print axioms sound_gauge
#print axioms remove_ingoing
#print axioms in_divergence
end AdS5CFT4.Gauge.BulkSound
