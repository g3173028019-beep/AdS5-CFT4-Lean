import AdS5CFT4.Perturbative.HHLGeodesic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Real tunnelling geodesic and complexified rotating sphere saddle

Wick rotating the spinning angles does *not* give a real path on the
sphere. Use independent Z+, Z− with the complex bilinear sigma-model metric,
not a positive Hermitian norm of the Wick-rotated string. This distinction
changes the dilaton vertex from the energy density to the winding density. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HHL
open Real GiantMagnon
set_option linter.unusedSimpArgs false

def horizontalV (c v:Vec) (κ τ:ℝ):Vec:=fun i=>deriv (fun t=>position c v κ t i) τ
def adsKinetic (r κ:ℝ) (c v:Vec) (τ:ℝ) :=((deriv (height r κ) τ)^2+
    normSq (horizontalV c v κ τ))/(height r κ τ)^2

theorem coordinates (r κ:ℝ) (c v:Vec) (τ:ℝ):
    deriv (height r κ) τ= -r*κ*h (κ*τ)*w (κ*τ) ∧
    ∀i,horizontalV c v κ τ i=κ*h (κ*τ)^2*v i:=by
  have U:HasDerivAt (fun t=>κ*t) κ τ:=by simpa using (hasDerivAt_id τ).const_mul κ
  constructor
  · change deriv (fun t=>r*h (κ*t)) τ=_
    convert (((h_jet _).comp τ U).const_mul r).deriv using 1 <;> first | rfl | ring
  · intro i;change deriv (fun t=>c i+w (κ*t)*v i) τ=_
    convert ((((w_jet _).comp τ U).mul_const (v i)).const_add (c i)).deriv using 1 <;> first | rfl | ring
theorem speed {r:ℝ} (R:0<r) (κ:ℝ) (c v:Vec) (V:normSq v=r^2) (τ:ℝ):
    adsKinetic r κ c v τ=κ^2:=by
  obtain ⟨T,K⟩:=coordinates r κ c v τ
  have A:normSq (horizontalV c v κ τ)=(κ*h (κ*τ)^2)^2*r^2:=by
    unfold normSq;simp only [K,mul_pow,←Finset.mul_sum];rw [←V];rfl
  have H:h (κ*τ)≠0:=by unfold h;positivity
  unfold adsKinetic;rw [A,T];unfold height;field_simp [R.ne',H]
  linear_combination κ^2*(hw_unit (κ*τ))
theorem real_antipodes (r κ:ℝ) (c v:Vec) (τ:ℝ) (R:normSq v=r^2):
    (height r κ τ)^2+squareDistance (position c v κ τ) c=r^2:=by
  rw [position,expand_distance,R];simp [height,normSq,dot];linear_combination r^2*(hw_unit (κ*τ))

def phase (a b t s:ℝ):ℂ:=(a:ℂ)*t+Complex.I*(b:ℂ)*s
def mode (a b t s:ℝ):ℂ:=(CircularString.rad:ℂ)*Complex.exp (phase a b t s)
def tV (a b t s:ℝ):ℂ:=deriv (fun x=>mode a b x s) t
def sV (a b t s:ℝ):ℂ:=deriv (fun x=>mode a b t x) s

theorem mode_derivs (a b t s:ℝ):
    tV a b t s=(a:ℂ)*mode a b t s ∧ sV a b t s=Complex.I*b*mode a b t s:=by
  have T:HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 t:=by simpa using (hasDerivAt_id t).ofReal_comp
  have S:HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 s:=by simpa using (hasDerivAt_id s).ofReal_comp
  unfold tV sV mode phase
  rw [((((T.const_mul (a:ℂ)).add_const (Complex.I*(b:ℂ)*s)).cexp).const_mul (CircularString.rad:ℂ)).deriv,
    ((((S.const_mul (Complex.I*(b:ℂ))).const_add ((a:ℂ)*t)).cexp).const_mul (CircularString.rad:ℂ)).deriv];constructor <;>ring

theorem opposite_pair (a b t s:ℝ):mode a b t s*mode (-a) (-b) t s=1/2:=by
  have P:phase (-a) (-b) t s= -phase a b t s:=by unfold phase;push_cast;ring
  have F:(CircularString.rad:ℂ)^2=1/2:=by simpa only [Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using congrArg Complex.ofReal CircularString.rad_sq
  unfold mode;rw [P,show ∀A B C:ℂ,A*B*(A*C)=A^2*(B*C) by intros;ring,←Complex.exp_add,add_neg_cancel,Complex.exp_zero,mul_one,F]

def induced (ω m t s:ℝ) (D E:ℝ→ℝ→ℝ→ℝ→ℂ):ℂ:=
  (D ω m t s*E (-ω) (-m) t s+D (-ω) (-m) t s*E ω m t s+
   D ω (-m) t s*E (-ω) m t s+D (-ω) m t s*E ω (-m) t s)/2

theorem wick_metric (ω m t s:ℝ):
    induced ω m t s tV tV= -(ω:ℂ)^2 ∧ induced ω m t s sV sV=(m:ℂ)^2 ∧ induced ω m t s tV sV=0:=by
  have W:=opposite_pair ω m t s
  have U:=opposite_pair ω (-m) t s;rw [neg_neg] at U
  simp only [induced,(mode_derivs ..).1,(mode_derivs ..).2,Complex.ofReal_neg]
  constructor
  · linear_combination -(ω:ℂ)^2*W-(ω:ℂ)^2*U
  constructor
  · calc
      _= -Complex.I^2*m^2*(mode ω m t s*mode (-ω) (-m) t s+
               mode ω (-m) t s*mode (-ω) m t s):=by ring
      _=_:=by rw [W,U,Complex.I_sq];ring
  · linear_combination -((ω:ℂ)*Complex.I*m)*W+((ω:ℂ)*Complex.I*m)*U

end AdS5CFT4.Perturbative.HHL
#print axioms AdS5CFT4.Perturbative.HHL.wick_metric
