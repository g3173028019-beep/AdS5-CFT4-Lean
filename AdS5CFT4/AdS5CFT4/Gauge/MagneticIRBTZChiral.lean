import AdS5CFT4.Gauge.MagneticIRBTZAnomaly
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The flat sector of the true 3d Maxwell–CS reduction is distinct
from its massive propagating modes. With fixed A_- (positive level)
and the specified local boundary term, the flat connection gives an
exact chiral source response. The CS action and choice of IR chiral
boundary condition are physical inputs, not a full flow matching into
the AdS5 ultraviolet theory. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticIR.Chiral
open Real

/-- On dx+∧dx− the Maxwell surface term vanishes for F=0, and
the CS surface variation is −k/(4π) A∧δA. -/
def csBoundary (k Ap Am hp hm:ℝ) : ℝ :=
  -k/(4*π)*(Ap*hm-Am*hp)

def fixedMinusCounterterm (k Ap Am:ℝ) : ℝ := -k/(4*π)*Ap*Am

theorem actual_fixed_minus (k Ap Am hp hm:ℝ) :
    csBoundary k Ap Am hp hm+
      deriv (fun t=>fixedMinusCounterterm k (Ap+t*hp) (Am+t*hm)) 0
      =-k/(2*π)*Ap*hm := by
  have a:HasDerivAt (fun t:ℝ=>Ap+t*hp) hp 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const hp).const_add Ap
  have b:HasDerivAt (fun t:ℝ=>Am+t*hm) hm 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const hm).const_add Am
  have c:=((a.mul b).const_mul (-k/(4*π))).deriv
  simp only [Pi.mul_apply] at c
  unfold fixedMinusCounterterm
  rw [show (fun t:ℝ=> -k/(4*π)*(Ap+t*hp)*(Am+t*hm))=
    fun t=> -k/(4*π)*((Ap+t*hp)*(Am+t*hm)) by funext t;ring,c]
  simp [csBoundary]
  ring

def fixedPlusCounterterm (k Ap Am:ℝ) : ℝ := k/(4*π)*Ap*Am

theorem actual_fixed_plus (k Ap Am hp hm:ℝ) :
    csBoundary k Ap Am hp hm+
      deriv (fun t=>fixedPlusCounterterm k (Ap+t*hp) (Am+t*hm)) 0
      =k/(2*π)*Am*hp := by
  have a:HasDerivAt (fun t:ℝ=>Ap+t*hp) hp 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const hp).const_add Ap
  have b:HasDerivAt (fun t:ℝ=>Am+t*hm) hm 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const hm).const_add Am
  have c:=((a.mul b).const_mul (k/(4*π))).deriv
  simp only [Pi.mul_apply] at c
  unfold fixedPlusCounterterm
  rw [show (fun t:ℝ=> k/(4*π)*(Ap+t*hp)*(Am+t*hm))=
    fun t=> k/(4*π)*((Ap+t*hp)*(Am+t*hm)) by funext t;ring,c]
  simp [csBoundary]
  ring

def Fourier (p x:ℝ) : ℂ := Complex.exp (((p*x:ℝ):ℂ)*Complex.I)

theorem actual_Fourier_jet (p x:ℝ) :
    HasDerivAt (Fourier p) ((p:ℂ)*Complex.I*Fourier p x) x := by
  have a:=((((hasDerivAt_id x).const_mul p).ofReal_comp).mul_const Complex.I).cexp
  apply a.congr_deriv
  simp [Fourier]
  ring

def wave (pp pm x y:ℝ) : ℂ := Fourier pp x*Fourier pm y

def curl (pp pm x y:ℝ) (Ap Am:ℂ) : ℂ :=
  deriv (fun t=>Am*wave pp pm t y) x - deriv (fun t=>Ap*wave pp pm x t) y

theorem true_flatness (pp pm x y:ℝ) (Ap Am:ℂ) :
    curl pp pm x y Ap Am=0 ↔ (pp:ℂ)*Am=(pm:ℂ)*Ap := by
  have a:=(((actual_Fourier_jet pp x).mul_const (Fourier pm y)).const_mul Am).deriv
  have b:=(((actual_Fourier_jet pm y).const_mul (Fourier pp x)).const_mul Ap).deriv
  unfold curl wave
  rw [a,b]
  have e : Am*((pp:ℂ)*Complex.I*Fourier pp x*Fourier pm y)-
      Ap*(Fourier pp x*((pm:ℂ)*Complex.I*Fourier pm y))=
      ((pp:ℂ)*Am-(pm:ℂ)*Ap)*(Complex.I*Fourier pp x*Fourier pm y):=by ring
  rw [e,mul_eq_zero]
  have F (p x:ℝ):Fourier p x≠0:=Complex.exp_ne_zero _
  rw [or_iff_left (mul_ne_zero (mul_ne_zero Complex.I_ne_zero (F pp x)) (F pm y)),
      sub_eq_zero]

theorem positive_level_response {pp pm k:ℝ} (hm:pm≠0) (x y:ℝ)
    (Ap Am:ℂ) (h:curl pp pm x y Ap Am=0) :
    ((k/(2*π):ℝ):ℂ)*Ap =
      ((k/(2*π)*pp/pm:ℝ):ℂ)*Am := by
  have H:=(true_flatness pp pm x y Ap Am).mp h
  have d:(pm:ℂ)≠0:=by exact_mod_cast hm
  rw [show Ap=(pp:ℂ)*Am/pm by apply (eq_div_iff d).mpr;linear_combination -H]
  push_cast
  ring

theorem negative_level_response {pp pm k:ℝ} (hp:pp≠0) (x y:ℝ)
    (Ap Am:ℂ) (h:curl pp pm x y Ap Am=0) :
    ((-k/(2*π):ℝ):ℂ)*Am =
      ((-k/(2*π)*pm/pp:ℝ):ℂ)*Ap := by
  have H:=(true_flatness pp pm x y Ap Am).mp h
  have d:(pp:ℂ)≠0:=by exact_mod_cast hp
  rw [show Am=(pm:ℂ)*Ap/pp by apply (eq_div_iff d).mpr;linear_combination H]
  push_cast
  ring

#print axioms actual_fixed_minus
#print axioms true_flatness
#print axioms positive_level_response
#print axioms negative_level_response
end AdS5CFT4.Gauge.MagneticIR.Chiral
