import AdS5CFT4.Gauge.BosonStarGeometry
import AdS5CFT4.Protected.TauDiskCoordinates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-! Actual rotating real canonical axion-dilaton pair in the exact classical
SU(1,1)/U(1) disk of the original IIB scalar action. The time dependent
fields have stationary stress; the phase U(1) is classical, not the
quantum modular group. Only the round S⁵ / F5 fixed truncation is used. -/
noncomputable section
namespace AdS5CFT4.Gauge.BosonStar
open Real AdS5CFT4.Moduli AdS5CFT4.Protected.Tau STU.Ix

def phi (ρ:ℝ→ℝ)(ω t r:ℝ):ℝ:=ρ r*cos (ω*t)
def chi (ρ:ℝ→ℝ)(ω t r:ℝ):ℝ:=ρ r*sin (ω*t)
def K(ρ:ℝ):ℝ:=1/(1-ρ^2/4)^2

theorem actual_jets {ρ:ℝ→ℝ}{p r:ℝ}(h:HasDerivAt ρ p r)(ω t:ℝ):
    HasDerivAt (fun z=>phi ρ ω z r) (-ω*ρ r*sin (ω*t)) t ∧
    HasDerivAt (fun z=>chi ρ ω z r) (ω*ρ r*cos (ω*t)) t ∧
    HasDerivAt (phi ρ ω t) (p*cos (ω*t)) r ∧
    HasDerivAt (chi ρ ω t) (p*sin (ω*t)) r:=by
  have T:HasDerivAt (fun s:ℝ=>ω*s) ω t:=by simpa using (hasDerivAt_id' t).const_mul ω
  refine ⟨?_,?_,h.mul_const _,h.mul_const _⟩
  · convert T.cos.const_mul (ρ r) using 1
    · rfl
    · ring
  · convert T.sin.const_mul (ρ r) using 1
    · rfl
    · ring

def jφ(ρ p ω t:ℝ):STU.Ix→ℝ
  | .t=> -ω*ρ*sin (ω*t)
  | .r=>p*cos (ω*t)
  | .x _=>0
def jχ(ρ p ω t:ℝ):STU.Ix→ℝ
  | .t=>ω*ρ*cos (ω*t)
  | .r=>p*sin (ω*t)
  | .x _=>0

theorem radial_time_pair(ρ p ω t:ℝ)(i j:STU.Ix):
    jφ ρ p ω t i*jφ ρ p ω t j+jχ ρ p ω t i*jχ ρ p ω t j=
      match i,j with
      | .t,.t=>ω^2*ρ^2
      | .r,.r=>p^2
      | _,_=>0:=by
  have e:=sin_sq_add_cos_sq (ω*t)
  cases i <;>cases j <;>simp [jφ,jχ]
  all_goals try ring
  · linear_combination ω^2*ρ^2*e
  · linear_combination p^2*e

theorem canonical_disk_radius(ρ t:ℝ): (ρ*cos t)^2+(ρ*sin t)^2=ρ^2:=by
  nlinarith [congrArg (fun z:ℝ=>ρ^2*z) (sin_sq_add_cos_sq t)]

/-- Trace-reversed Einstein source from R−1/2 G ∂φ∂φ, so the factor 1/2
is fixed by variation of the common gravitational prefactor. -/
def source(ρ p ω t:ℝ)(i j:STU.Ix):ℝ:=
    (jφ ρ p ω t i*jφ ρ p ω t j+jχ ρ p ω t i*jχ ρ p ω t j)/
      (2*(1-((ρ*cos (ω*t))^2+(ρ*sin (ω*t))^2)/4)^2)

theorem actual_stationary_source(ρ p ω t:ℝ)(i j:STU.Ix):
    source ρ p ω t i j=K ρ/2*(match i,j with
      | .t,.t=>ω^2*ρ^2
      | .r,.r=>p^2
      | _,_=>0):=by
  rw [source,canonical_disk_radius,radial_time_pair]
  unfold K
  by_cases D:1-ρ^2/4=0
  · simp [D]
  · field_simp [D] <;>ring

def mixedTemp(F d ρ ω:ℝ):ℝ:= -K ρ*exp (2*d)*ω^2*ρ^2/(2*F)
def mixedRad(F ρ p:ℝ):ℝ:=K ρ*F*p^2/2

theorem actual_mixed_source {F:ℝ}(fp:0<F)(d r ρ p ω t:ℝ)(i j:STU.Ix):
    source ρ p ω t i j=g F d r i j*
      (match i with | .t=>mixedTemp F d ρ ω | .r=>mixedRad F ρ p | .x _=>0):=by
  rw [actual_stationary_source]
  have e:exp (-2*d)*exp (2*d)=1:=by rw [←exp_add,show -2*d+2*d=0 by ring,exp_zero]
  cases i <;>cases j <;>simp [g,mixedTemp,mixedRad]
  all_goals try ring
  · calc
      _ = (exp (-2*d)*exp (2*d))*(K ρ/2*(ω^2*ρ^2)) := by rw [e,one_mul];ring
      _ = _ := by field_simp [fp.ne'] <;>ring
  · field_simp [fp.ne']

/-- With genuine mass lapse F=1+r²−m/r², the actual spatial Einstein
row and the actual radial-temporal difference are equivalent to the
two physical first-order mass/redshift constraints. -/
def lapse(m r:ℝ):ℝ:=1+r^2-m/r^2
def lapse1(m m1 r:ℝ):ℝ:=2*r-m1/r^2+2*m/r^3
def lapse2(m m1 m2 r:ℝ):ℝ:=2-m2/r^2+4*m1/r^3-6*m/r^4

theorem actual_constraints {m m1 d d1 ρ p ω z:ℝ}
    (rp:0<z)(fp:0<lapse m z):
    (sphere (lapse m z) (lapse1 m m1 z) d1 z= -4 ∧
      -3*lapse m z*d1/z=mixedRad (lapse m z) ρ p-mixedTemp (lapse m z) d ρ ω) ↔
    (d1= -z/6*K ρ*(p^2+exp (2*d)*ω^2*ρ^2/(lapse m z)^2) ∧
     m1=z^3/6*K ρ*(lapse m z*p^2+exp (2*d)*ω^2*ρ^2/lapse m z)):=by
  have E:sphere (lapse m z) (lapse1 m m1 z) d1 z+4=m1/z^3+lapse m z*d1/z:=by
    unfold sphere lapse1 lapse;field_simp [rp.ne'] <;>ring
  have R:(-3*lapse m z*d1/z=mixedRad (lapse m z) ρ p-mixedTemp (lapse m z) d ρ ω) ↔
      d1= -z/6*K ρ*(p^2+exp (2*d)*ω^2*ρ^2/(lapse m z)^2):=by
    unfold mixedRad mixedTemp
    constructor <;>intro h <;>field_simp [fp.ne',rp.ne'] at h ⊢ <;>nlinarith only [h]
  rw [R]
  constructor
  · rintro ⟨h,hd⟩
    refine ⟨hd,?_⟩
    rw [h,neg_add_cancel,hd] at E
    field_simp [fp.ne',rp.ne'] at E ⊢
    nlinarith [E]
  · rintro ⟨hd,h⟩
    refine ⟨?_,hd⟩
    have Z:z^3/6*K ρ*(lapse m z*p^2+exp (2*d)*ω^2*ρ^2/lapse m z)/z^3+
        lapse m z*(-z/6*K ρ*(p^2+exp (2*d)*ω^2*ρ^2/(lapse m z)^2))/z=0:=by
      field_simp [fp.ne',rp.ne'] <;>ring
    rw [hd,h] at E ⊢
    linarith
#print axioms actual_jets
#print axioms actual_mixed_source
#print axioms actual_constraints
end AdS5CFT4.Gauge.BosonStar
