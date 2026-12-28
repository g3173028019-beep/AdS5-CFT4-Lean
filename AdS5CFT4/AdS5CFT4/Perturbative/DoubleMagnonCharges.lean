import AdS5CFT4.Perturbative.DoubleMagnonGeometry
import AdS5CFT4.Perturbative.GiantMagnonCharge

/-! # Exact conserved energy-minus-spin during the collision

Integrate the temporal-gauge Noether density on a finite interval first.
Its primitive is a bounded rational hyperbolic expression whose boundary
jump at spatial infinity is independent of time, giving exactly twice
the isolated soliton gap at every stage of scattering. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantMagnon.Double
open Real Filter Penrose
open scoped Topology Interval
set_option linter.unusedSimpArgs false

def totalCurrent (s v T U : ℝ) :=s-angular (emb s v T U) (VT s v T U)
def prim (s v T U : ℝ) :=2*s*v^2*sinh U*cosh U/D v (cosh U) (sinh (v*T))
def readNumerator (s v x y m : ℝ) :=2*s*v^2*((x^2+y^2)*D v y m-x*y*Dx v x y)

theorem charge_poly {s v x y m h : ℝ} (S : s^2+v^2=1) (X : y^2-x^2=1) (M : h^2-m^2=1) :
    s*D v y m^2-(N s v x y m h 0*Nt s v x y m h 1-N s v x y m h 1*Nt s v x y m h 0)=
      readNumerator s v x y m:=by
  simp [N,Nt,D,Dt,readNumerator,Dx];grobner

theorem current {s v : ℝ} (V : 0<v) (S : s^2+v^2=1) (T U : ℝ) :
    totalCurrent s v T U=readNumerator s v (sinh U) (cosh U) (sinh (v*T))/D v (cosh U) (sinh (v*T))^2:=by
  obtain ⟨X,A,_⟩:=actual_components V s T U
  rw [totalCurrent,X,A,fromBody,fromBody,(frame ..).2]
  let x:=sinh U;let y:=cosh U;let m:=sinh (v*T);let h:=cosh (v*T)
  have C:=charge_poly S (cosh_sq_sub_sinh_sq U) (cosh_sq_sub_sinh_sq (v*T))
  have Z:=(denominator V U T).ne'
  unfold vel;field_simp [Z];linear_combination D v y m*C

theorem prim_jet {s v : ℝ} (V : 0<v) (S : s^2+v^2=1) (T U : ℝ) :
    HasDerivAt (prim s v T) (totalCurrent s v T U) U:=by
  have P:=(((hasDerivAt_sinh U).const_mul (2*s*v^2)).mul (hasDerivAt_cosh U))
  have Q:=(((hasDerivAt_cosh U).pow 2).const_mul (v^2)).add_const (sinh (v*T)^2)
  apply (P.div Q (denominator V U T).ne').congr_deriv
  rw [current V S];unfold readNumerator D Dx;simp only [Pi.mul_apply,Pi.pow_apply];ring

theorem integrated {s v : ℝ} (V : 0<v) (S : s^2+v^2=1) (T L R : ℝ) :
    ∫ U in L..R,totalCurrent s v T U=prim s v T R-prim s v T L:=by
  have C : Continuous (totalCurrent s v T):=by
    rw [funext (current V S T)];unfold readNumerator D Dx;fun_prop (disch:=intro u;positivity)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun U _=>prim_jet V S T U) (C.intervalIntegrable _ _)

theorem prim_far {s v : ℝ} (V : 0<v) (T : ℝ) :
    Tendsto (prim s v T) atTop (𝓝 (2*s)) ∧ Tendsto (prim s v T) atBot (𝓝 (-(2*s))):=by
  have X (U : ℝ) : prim s v T U=2*s*v^2*w U/(v^2+(sinh (v*T)*GiantMagnon.h U)^2):=by
    unfold prim w GiantMagnon.h D;rw [Real.tanh_eq_sinh_div_cosh]
    have N : v^2+(sinh (v*T)*(1/cosh U))^2=(v^2*cosh U^2+sinh (v*T)^2)/cosh U^2:=by field_simp <;>ring
    rw [N];field_simp [(denominator V U T).ne'] <;>ring
  have L:=((far.1.const_mul (2*s*v^2)).div (((far.2.2.1.const_mul (sinh (v*T))).pow 2).const_add (v^2)) (by simp [V.ne']))
  have R:=((far.2.1.const_mul (2*s*v^2)).div (((far.2.2.2.const_mul (sinh (v*T))).pow 2).const_add (v^2)) (by simp [V.ne']))
  constructor
  · convert L.congr (fun u=> (X u).symm) using 1;simp [V.ne']
  · convert R.congr (fun u=> (X u).symm) using 1;simp [V.ne'];field_simp [V.ne']

theorem conserved_pair {s v : ℝ} (V : 0<v) (S : s^2+v^2=1) (T tension : ℝ) :
    Tendsto (fun R=>tension*∫ U in -R..R,totalCurrent s v T U) atTop (𝓝 (4*s*tension)):=by
  have P:=prim_far (s:=s) V T
  have H:=(P.1.sub (P.2.comp (tendsto_neg_atTop_atBot (G:=ℝ)))).const_mul tension
  have F : tension*(2*s- -(2*s))=4*s*tension:=by ring
  simpa only [integrated V S,Function.comp_def,F] using H

end AdS5CFT4.Perturbative.GiantMagnon.Double
#print axioms AdS5CFT4.Perturbative.GiantMagnon.Double.conserved_pair
