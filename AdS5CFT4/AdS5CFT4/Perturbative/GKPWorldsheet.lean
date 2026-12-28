import AdS5CFT4.Perturbative.CircularStringGeometry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Folded rotating GKP string on the true D3 AdS₃ ambient quadric

Use the nonsingular angular coordinate θ across both folds:
sinhρ=q sinθ, coshρ=√(1+q² sin²θ). Its strictly positive conformal
coordinate Jacobian is dσ/dθ=q/(κ coshρ). No square-root singularity
at the turning point has been discarded. The explicit rotating two-plane
embedding solves both Virasoro constraints and the normal sigma-model
equation in every ambient component, including where the induced metric
vanishes at the moving tips.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP
open Real Penrose Set
open scoped BigOperators Topology
set_option linter.unusedSimpArgs false

def r (q θ : ℝ) := q*sin θ
def c (q θ : ℝ) := Real.sqrt (1+(r q θ)^2)
def jac (q κ θ : ℝ) := q/(κ*c q θ)
def dsC (q κ θ : ℝ) := κ*r q θ*cos θ
def dsR (q κ θ : ℝ) := κ*c q θ*cos θ

theorem c_pos (q θ : ℝ) : 0<c q θ := by unfold c;positivity
theorem c_sq (q θ : ℝ) : (c q θ)^2=1+(r q θ)^2 := Real.sq_sqrt (by positivity)
theorem jac_pos {q κ : ℝ} (Q : 0<q) (K : 0<κ) (θ : ℝ) : 0<jac q κ θ :=by unfold jac;positivity [c_pos q θ]

def frame (k w t a b d e : ℝ) : Amb :=
 sixAmb (turnA (k*t) a b) (turnB (k*t) a b) ![turnA (w*t) d e,turnB (w*t) d e,0,0]
theorem frame_pair (k w t a b d e A B D E : ℝ) :
    amb (frame k w t a b d e) (frame k w t A B D E)= -(a*A+b*B)+d*D+e*E := by
  simp only [frame,sixAmb_pair,d4,Fin.sum_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,zero_mul,add_zero,zero_add]
  change -_*_-_*_+(_*_+_*_+0*0+0*0)=_
  linarith [turn_dot (k*t) a b A B,turn_dot (w*t) d e D E]
def X (q k w t θ : ℝ) := frame k w t (c q θ) 0 (r q θ) 0
def Vt (q k w t θ : ℝ) := frame k w t 0 (k*c q θ) 0 (w*r q θ)
def Vs (q k w t θ : ℝ) := frame k w t (dsC q k θ) 0 (dsR q k θ) 0

theorem actual_quadric (q k w t θ : ℝ) : amb (X q k w t θ) (X q k w t θ)= -1 := by
  rw [X,frame_pair];nlinarith [c_sq q θ]
theorem virasoro {q k w : ℝ} (Q : 0<q) (om : w^2=k^2*(1+1/q^2)) (t θ : ℝ) :
    amb (Vt q k w t θ) (Vs q k w t θ)=0 ∧
    amb (Vt q k w t θ) (Vt q k w t θ)= -(k^2*cos θ^2) ∧
    amb (Vs q k w t θ) (Vs q k w t θ)=k^2*cos θ^2 := by
  simp only [Vt,Vs,frame_pair,dsR,dsC]
  refine ⟨by ring,?_,?_⟩
  · have cs:=c_sq q θ
    have omega : q^2*w^2=q^2*k^2+k^2 := by rw [om];field_simp
    unfold r at *
    linear_combination -k^2*cs+(sin θ)^2*omega + k^2*(Real.sin_sq_add_cos_sq θ)
  · linear_combination (k*cos θ)^2*c_sq q θ

theorem dR (q θ : ℝ) : HasDerivAt (r q) (q*cos θ) θ := (Real.hasDerivAt_sin θ).const_mul q
theorem dC (q θ : ℝ) : HasDerivAt (c q) (r q θ*q*cos θ/c q θ) θ := by
  have e:=(((dR q θ).pow 2).const_add 1).sqrt (show 1+(r q θ)^2≠0 by positivity)
  convert e using 1
  · rfl
  · change _=2*(r q θ)^(2-1)*(q*cos θ)/(2*c q θ)
    norm_num;ring

def IsDs (q k : ℝ) (f : ℝ→ℝ) (v θ : ℝ) := HasDerivAt f (v*jac q k θ) θ
theorem first_profiles {q k : ℝ} (Q : 0<q) (K : 0<k) (θ : ℝ) :
    IsDs q k (c q) (dsC q k θ) θ ∧ IsDs q k (r q) (dsR q k θ) θ := by
  unfold IsDs
  constructor
  · convert dC q θ using 1;unfold dsC jac;field_simp <;> ring
  · convert dR q θ using 1;unfold dsR jac;field_simp [(c_pos q θ).ne'] <;> ring

theorem second_profiles {q k : ℝ} (Q : 0<q) (K : 0<k) (θ : ℝ) :
    IsDs q k (dsC q k) (k^2*c q θ*(cos θ^2-sin θ^2)) θ ∧
    IsDs q k (dsR q k) (k^2*r q θ*(cos θ^2-sin θ^2-1/q^2)) θ := by
  have A:=((dR q θ).const_mul k).mul (Real.hasDerivAt_cos θ)
  have B:=((dC q θ).const_mul k).mul (Real.hasDerivAt_cos θ)
  unfold IsDs
  constructor
  · convert A using 1
    · rfl
    · unfold jac r;field_simp [(c_pos q θ).ne'] <;>ring
  · convert B using 1
    · rfl
    unfold jac
    field_simp [Q.ne',K.ne',(c_pos q θ).ne']
    have h:=c_sq q θ
    unfold r at *
    linear_combination q*sin θ*h

def amp (p : Bool) (q θ : ℝ) := if p then r q θ else c q θ
def sDer (p : Bool) (q k θ : ℝ) := if p then dsR q k θ else dsC q k θ
def sDer2 (p : Bool) (q k θ : ℝ) := if p then k^2*r q θ*(cos θ^2-sin θ^2-1/q^2)
  else k^2*c q θ*(cos θ^2-sin θ^2)
def f (p : Bool) (q k w a b t θ : ℝ) :=
  amp p q θ*CircularString.wave a b ((if p then w else k)*t)

theorem component_jets {q k : ℝ} (Q : 0<q) (K : 0<k) (p : Bool) (w a b t θ : ℝ) :
    let Ω:=if p then w else k
    let W:=CircularString.wave a b (Ω*t)
    HasDerivAt (fun τ=>f p q k w a b τ θ) (amp p q θ*Ω*CircularString.wave b (-a) (Ω*t)) t ∧
    HasDerivAt (fun τ=>amp p q θ*Ω*CircularString.wave b (-a) (Ω*τ)) (-Ω^2*f p q k w a b t θ) t ∧
    IsDs q k (fun z=>f p q k w a b t z) (sDer p q k θ*W) θ ∧
    IsDs q k (fun z=>sDer p q k z*W) (sDer2 p q k θ*W) θ := by
  let Ω:=if p then w else k
  let W:=CircularString.wave a b (Ω*t)
  have A:= (CircularString.curve_wave a b t Ω 0).const_mul (amp p q θ)
  have B:= (CircularString.curve_wave b (-a) t Ω 0).const_mul (amp p q θ*Ω)
  simp only [add_zero] at A B
  refine ⟨?_,?_,?_,?_⟩
  · convert A using 1
    · rfl
    · dsimp [Ω];ring
  · convert B using 1
    · dsimp [Ω,f,CircularString.wave];ring
  · have e : IsDs q k (amp p q) (sDer p q k θ) θ :=by cases p;exact (first_profiles Q K θ).1;exact (first_profiles Q K θ).2
    unfold IsDs at *
    convert e.mul_const W using 1 <;> first | rfl | (dsimp [W,Ω];ring)
  · have e : IsDs q k (sDer p q k) (sDer2 p q k θ) θ :=by cases p;exact (second_profiles Q K θ).1;exact (second_profiles Q K θ).2
    unfold IsDs at *
    convert e.mul_const W using 1 <;> first | rfl | (dsimp [W,Ω];ring)

theorem normal_equation {q k w : ℝ} (Q : 0<q) (om : w^2=k^2*(1+1/q^2)) (p : Bool) (a b t θ : ℝ) :
    -(if p then w else k)^2*f p q k w a b t θ-
      sDer2 p q k θ*CircularString.wave a b ((if p then w else k)*t)=
    -(2*k^2*cos θ^2)*f p q k w a b t θ := by
  cases p <;> simp only [f,sDer2,amp,Bool.false_eq_true,ite_false,ite_true,om]
  · linear_combination k^2*c q θ*CircularString.wave a b (k*t)*(Real.sin_sq_add_cos_sq θ)
  · linear_combination k^2*r q θ*CircularString.wave a b (w*t)*(Real.sin_sq_add_cos_sq θ)

end AdS5CFT4.Perturbative.GKP
#print axioms AdS5CFT4.Perturbative.GKP.virasoro
#print axioms AdS5CFT4.Perturbative.GKP.component_jets
#print axioms AdS5CFT4.Perturbative.GKP.normal_equation
