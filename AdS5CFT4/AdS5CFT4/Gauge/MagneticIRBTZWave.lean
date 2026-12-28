import AdS5CFT4.Gauge.MagneticIRBTZCartan
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Actual time-dependent homogeneous electric fields in the previously
checked magnetic BTZ×R² throat.  After polarization as an eigenvector
of the original STU CS matrix, the effective 3D mass μ appears with its
sign.  EF coordinates are nonsingular at the future horizon. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticIR.Wave
open Real Matrix Filter
open scoped Topology
open AdS5CFT4.Gauge.MagneticIR
open AdS5CFT4.Gauge.MagneticBTZ (f)

def amp (s v:ℝ):ℝ:=exp (s*v)
theorem amp_jet (s v:ℝ):HasDerivAt (amp s) (s*amp s v) v:=by
  apply ((hasDerivAt_id v).const_mul s).exp.congr_deriv
  unfold amp
  simp
  ring

def wavePotential (s B:ℝ) (A C:ℝ→ℝ) (v r x:ℝ) : I→ℝ
  | .inl i=>if i=0 then amp s v*A r else if i=2 then amp s v*C r else 0
  | .inr i=>if i=1 then B*x else 0

def dcoord (i:I) (F:ℝ→ℝ→ℝ→ℝ) (v r x:ℝ) : ℝ :=
  match i with
  | .inl j=>if j=0 then deriv (fun t=>F t r x) v else
    if j=1 then deriv (fun t=>F v t x) r else 0
  | .inr j=>if j=0 then deriv (F v r) x else 0

def rawF (s B:ℝ) (A C:ℝ→ℝ) (v r x:ℝ) : Matrix I I ℝ :=
  fun i j=> dcoord i (fun t u y=>wavePotential s B A C t u y j) v r x-
    dcoord j (fun t u y=>wavePotential s B A C t u y i) v r x

theorem true_wave_F {r v x a b s B:ℝ} {A C:ℝ→ℝ} (a0:HasDerivAt A a r)
    (b0:HasDerivAt C b r) :
    rawF s B A C v r x=fullField (amp s v*a) (amp s v*b) (s*amp s v*C r) B := by
  have D:deriv (fun t=>B*t) x=B:=by simpa using ((hasDerivAt_id x).const_mul B).deriv
  have da:=(a0.const_mul (amp s v)).deriv
  have db:=(b0.const_mul (amp s v)).deriv
  have c:=( (amp_jet s v).mul_const (C r)).deriv
  ext i j
  rcases i with i|i <;>rcases j with j|j <;>fin_cases i <;>fin_cases j <;>
    norm_num [rawF,dcoord,wavePotential,fullField,extField,magField,D,da,db,c] <;>ring

def U (ell:ℝ) (a:ℝ→ℝ) (r:ℝ):ℝ:=r/ell*a r
def Vr (ell:ℝ) (b:ℝ→ℝ) (r:ℝ):ℝ:= -ell/r*b r
def Vv (ell H:ℝ) (b e:ℝ→ℝ) (r:ℝ):ℝ:=ell/r*(e r+f ell H r*b r)

def starWave (ell H W B s:ℝ) (a b e:ℝ→ℝ) (v r:ℝ) (i:Fin 3):ℝ:=
  starExternal ell H W r (amp s v*a r) (amp s v*b r) (amp s v*e r) B i

theorem wave_hodge {ell r W:ℝ} (he:0<ell) (hr:0<r) (hw:0<W)
    (H B s:ℝ) (a b e:ℝ→ℝ) (v:ℝ) :
    (fun i=>starWave ell H W B s a b e v r i) =
      ![W*amp s v*Vv ell H b e r,W*amp s v*Vr ell b r,W*amp s v*U ell a r] := by
  funext i
  have G:=congrFun (hodge_external he hr hw H (amp s v*a r) (amp s v*b r) (amp s v*e r) B) i
  change starExternal ell H W r (amp s v*a r) (amp s v*b r) (amp s v*e r) B i = _
  rw [G]
  fin_cases i <;> norm_num [Vv,Vr,U] <;>ring

def timeRow (P:ℝ→ℝ→Fin 3→ℝ) (v r:ℝ) : ℝ :=
  deriv (fun t=>P t r 1) v - deriv (fun t=>P v t 0) r
def zRow (P:ℝ→ℝ→Fin 3→ℝ) (v r:ℝ) : ℝ := deriv (fun t=>P t r 2) v
def radRow (P:ℝ→ℝ→Fin 3→ℝ) (v r:ℝ) : ℝ := deriv (fun t=>P v t 2) r

theorem raw_exterior {ell W r s vp up:ℝ} (he:0<ell) (hw:0<W) (hr:0<r)
    (H B v:ℝ) {a b e:ℝ→ℝ}
    (dV:HasDerivAt (Vv ell H b e) vp r) (dU:HasDerivAt (U ell a) up r) :
    timeRow (starWave ell H W B s a b e) v r =
      W*amp s v*(s*Vr ell b r-vp) ∧
    zRow (starWave ell H W B s a b e) v r =
      W*amp s v*(s*U ell a r) ∧
    radRow (starWave ell H W B s a b e) v r = W*amp s v*up := by
  have E1:(fun t=>starWave ell H W B s a b e t r 1) =
      fun t=>W*amp s t*Vr ell b r:=by
    funext t
    exact congrFun (wave_hodge he hr hw H B s a b e t) 1
  have E2:(fun t=>starWave ell H W B s a b e t r 2) =
      fun t=>W*amp s t*U ell a r:=by
    funext t
    exact congrFun (wave_hodge he hr hw H B s a b e t) 2
  have E0:(fun t=>starWave ell H W B s a b e v t 0)=ᶠ[𝓝 r]
      (fun t=>W*amp s v*Vv ell H b e t):=(eventually_gt_nhds hr).mono fun t ht=>
    congrFun (wave_hodge he ht hw H B s a b e v) 0
  have E3:(fun t=>starWave ell H W B s a b e v t 2)=ᶠ[𝓝 r]
      (fun t=>W*amp s v*U ell a t):=(eventually_gt_nhds hr).mono fun t ht=>
    congrFun (wave_hodge he ht hw H B s a b e v) 2
  rw [timeRow,zRow,radRow,E1,E2,
    (((amp_jet s v).const_mul W).mul_const (Vr ell b r)).deriv,
    (((amp_jet s v).const_mul W).mul_const (U ell a r)).deriv,
    ((dV.const_mul (W*amp s v)).congr_of_eventuallyEq E0).deriv,
    ((dU.const_mul (W*amp s v)).congr_of_eventuallyEq E3).deriv]
  constructor
  · ring
  · constructor <;>ring

/-- These are the three original omitted-plane exterior equations after
the already verified eigenpolarization; no harmonic approximation. -/
def waveEq (ell H W B mu s:ℝ) (a b e:ℝ→ℝ) (v r:ℝ) : Prop :=
  let P:=starWave ell H W B s a b e
  timeRow P v r-W*mu*amp s v*a r=0 ∧
  zRow P v r+W*mu*amp s v*e r=0 ∧
  radRow P v r+W*mu*amp s v*b r=0

theorem wave_equiv {ell W r s vp up:ℝ} (he:0<ell) (hw:0<W) (hr:0<r)
    (H B mu v:ℝ) {a b e:ℝ→ℝ}
    (dV:HasDerivAt (Vv ell H b e) vp r) (dU:HasDerivAt (U ell a) up r) :
    waveEq ell H W B mu s a b e v r ↔
      vp=s*Vr ell b r-mu*a r ∧ s*U ell a r+mu*e r=0 ∧ up=-mu*b r := by
  dsimp only [waveEq]
  have E:=raw_exterior (s:=s) he hw hr H B v dV dU
  rw [E.1,E.2.1,E.2.2]
  have Q:W*amp s v≠0:=mul_ne_zero hw.ne' (exp_ne_zero _)
  constructor <;> rintro ⟨x,y,z⟩
  · have a0:W*amp s v*(s*Vr ell b r-vp-mu*a r)=0:=by linear_combination x
    have b0:W*amp s v*(s*U ell a r+mu*e r)=0:=by linear_combination y
    have c0:W*amp s v*(up+mu*b r)=0:=by linear_combination z
    rcases mul_eq_zero.mp a0 with h|h;exact (Q h).elim
    rcases mul_eq_zero.mp b0 with j|j;exact (Q j).elim
    rcases mul_eq_zero.mp c0 with l|l;exact (Q l).elim
    exact ⟨by linarith,j,by linarith⟩
  · rw [x,z]
    refine ⟨by ring,?_,by ring⟩
    linear_combination (W*amp s v)*y

/-- The same time-dependent exterior CS source comes from the actual
five-dimensional other-two-Cartan wedge, with no new mass input. -/
theorem eigen_wedge {B W mu:ℝ} (hw:0<W) (x:Three) (eigen:∀i,mix B W x i=mu*x i)
    (a b e:ℝ) (i j k:Fin 3) :
    wedgeRow
      (fullField (((∑q:Fin 3,x q)-x i)*a) (((∑q:Fin 3,x q)-x i)*b)
        (((∑q:Fin 3,x q)-x i)*e) B)
      (fullField 0 0 0 B) j k =
      W*mu*x i*extField a b e j k := by
  rw [wedge_original]
  have h:=eigen i
  unfold mix at h
  field_simp [hw.ne'] at h
  have h0:extField 0 0 0 j k=0:=by fin_cases j <;>fin_cases k <;>norm_num [extField]
  have h1:extField (((∑q:Fin 3,x q)-x i)*a) (((∑q:Fin 3,x q)-x i)*b)
        (((∑q:Fin 3,x q)-x i)*e) j k =
      ((∑q:Fin 3,x q)-x i)*extField a b e j k:=by
    fin_cases j <;>fin_cases k <;>norm_num [extField] <;>ring
  rw [h0,mul_zero,add_zero,h1,←mul_assoc,h]
  ring

#print axioms true_wave_F
#print axioms raw_exterior
#print axioms wave_equiv
#print axioms eigen_wedge
end AdS5CFT4.Gauge.MagneticIR.Wave
