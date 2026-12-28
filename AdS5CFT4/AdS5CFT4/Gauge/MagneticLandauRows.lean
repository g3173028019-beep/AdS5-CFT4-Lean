import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Magnetized SYM Weyl components: actual oscillator rows and torus gluing
M=n+1>0 is the number of flux quanta seen by this particular charge.
The covariant Dirac factor in Landau gauge is ∂ₓ+i∂ᵧ+Bx;
the Y-Fourier coefficient has drift B(x−Xk/M), since BXY=2πM.
For the opposite factor the drift changes sign, and normalization
kills the nominal rising Gaussian. The longitudinal direction is free. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticLandau
open Complex Real Filter Set
open scoped Topology
structure Box where
  n:ℕ
  X:ℝ
  Y:ℝ
  B:ℝ
  x_pos:0<X
  y_pos:0<Y
  b_pos:0<B
  quantized:B*X*Y=2*Real.pi*((n:ℝ)+1)
def M (d:Box):ℕ:=d.n+1
instance (d:Box):NeZero (M d):=⟨Nat.succ_ne_zero _⟩
def step (d:Box):=d.X/((d.n:ℝ)+1)
def center (d:Box) (k:ℤ):=step d*k
def K (d:Box) (k:ℤ):=2*Real.pi*k/d.Y
theorem step_pos (d:Box):0<step d:=div_pos d.x_pos (by positivity)
theorem row_momentum (d:Box) (k:ℤ):K d k=d.B*center d k:=by
  unfold K center step;field_simp [d.y_pos.ne',show (d.n:ℝ)+1≠0 by positivity];linear_combination -k*d.quantized
theorem shift (d:Box) (k:ℤ):center d (k+(M d:ℤ))=center d k+d.X:=by
  unfold center step M;push_cast;field_simp [show (d.n:ℝ)+1≠0 by positivity] <;>ring
def gauss (d:Box) (sign:ℝ) (k:ℤ) (x:ℝ):=Real.exp (-sign*d.B/2*(x-center d k)^2)
def drift (d:Box) (sign:ℝ) (k:ℤ) (x:ℝ):= -sign*(d.B*x-K d k)
abbrev Row:=ℤ→ℝ→ℂ
def solves (d:Box) (sign:ℝ) (F:Row):Prop:=
  ∀k x,HasDerivAt (F k) ((drift d sign k x:ℂ)*F k x) x
def glued (d:Box) (F:Row):Prop:=∀ k x,F (k+(M d:ℤ)) (x+d.X)=F k x
def normal (F:Row):Prop:=Summable (fun k:ℤ=>‖F k 0‖^2)
def amp (d:Box) (F:Row) (k:ℤ):=F k (center d k)
theorem gauss_jet (d:Box) (sign:ℝ) (k:ℤ) (x:ℝ):
    HasDerivAt (gauss d sign k) (drift d sign k x*gauss d sign k x) x:=by
  have e:=(((((hasDerivAt_id' x).sub_const (center d k)).pow 2).const_mul (-sign*d.B/2)).exp)
  apply e.congr_deriv;unfold gauss drift;rw [row_momentum];simp only [Pi.pow_apply];ring
theorem gcenter (d:Box) (sign:ℝ) (k:ℤ):gauss d sign k (center d k)=1:=by simp [gauss]
theorem gshift (d:Box) (sign:ℝ) (k:ℤ) (x:ℝ):gauss d sign (k+(M d:ℤ)) (x+d.X)=gauss d sign k x:=by
  unfold gauss;rw [shift];ring_nf

theorem classify_row (d:Box) (sign:ℝ) (F:Row) (e:solves d sign F) (k:ℤ) (x:ℝ):
    F k x=amp d F k*(gauss d sign k x:ℂ):=by
  let g:=gauss d sign k
  have ng (x:ℝ):(g x:ℂ)≠0:=ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have D (t:ℝ):HasDerivAt (fun u:ℝ=>F k u/(g u:ℂ)) 0 t:=by
    apply ((e k t).fun_div (gauss_jet d sign k t).ofReal_comp (ng t)).congr_deriv
    change ((_ :ℂ)*_*_ -_*((drift d sign k t*gauss d sign k t:ℝ):ℂ))/_=0;push_cast;ring
  have q:=is_const_of_deriv_eq_zero (fun t=>(D t).differentiableAt) (fun t=>(D t).deriv) x (center d k)
  change F k x/(g x:ℂ)=amp d F k/(gauss d sign k (center d k):ℂ) at q
  rw [gcenter,ofReal_one,div_one] at q;exact (div_eq_iff (ng x)).mp q
theorem amp_period (d:Box) (F:Row) (h:glued d F):Function.Periodic (amp d F) (M d:ℤ):=by
  intro k;unfold amp;rw [shift,h]
theorem periodic_repr (d:Box) (c:ℤ→ℂ) (h:Function.Periodic c (M d:ℤ)) (k:ℤ):
    c (((k:ZMod (M d)).val:ℕ):ℤ)=c k:=by
  rw [ZMod.val_intCast]
  have H:=h.int_mul (k/(M d:ℤ)) (k%(M d:ℤ))
  change c (k%(M d:ℤ)+(k/(M d:ℤ))*(M d:ℤ))=c (k%(M d:ℤ)) at H
  rw [mul_comm (k/(M d:ℤ)) (M d:ℤ),Int.emod_add_mul_ediv] at H;exact H.symm
#print axioms classify_row
#print axioms periodic_repr
end AdS5CFT4.Gauge.MagneticLandau
