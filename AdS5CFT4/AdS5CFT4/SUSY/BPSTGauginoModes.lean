import AdS5CFT4.SUSY.BPSTGauginoClifford
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Genuine regular-gauge one-instanton gaugino variations in the
normalization λ=(F_μν σ^μν/2) ζ of hep-th/9807033 Eq.(26),
ζ=ξ+x·σ η̄. The two independent Weyl parameters are columns acted
on by matrices SS/SC below. These are ordinary first-order
fermionic profiles, before any higher Grassmann backreaction.
All derivatives are actual derivatives in the four affine coordinates. -/
noncomputable section
open scoped Matrix BigOperators
namespace AdS5CFT4.SUSY.BPSTGaugino
open AdS5CFT4.Localization.BPSTConnection AdS5CFT4.Localization.BPSTWeylSpin

def profile (r:ℝ)(q:X):ℝ:= -4*r^2/(D r q)^2
def slope (r:ℝ)(q:X)(i:Fin 4):ℝ:=(-4*q i/D r q)*profile r q
def SS (r:ℝ)(q:X)(a:Fin 3):M:=profile r q • qa a
def SC (r:ℝ)(q:X)(a:Fin 3):M:=profile r q • (qa a*slash q)

theorem SS_from_variation {r:ℝ}(hr:0<r)(q:X)(a:Fin 3):
 SS r q a=(1/2:ℂ) • form r q a:=by
 rw [form_eq hr,SS,RCLike.real_smul_eq_coe_smul (K:=ℂ)]
 change (↑(profile r q):ℂ) • qa a=
   (1/2:ℂ) • (↑(profile r q):ℂ) • (2:ℂ) • qa a
 simp only [smul_smul]
 congr 1
 ring
theorem SC_from_variation {r:ℝ}(hr:0<r)(q:X)(a:Fin 3):
 SC r q a=((1/2:ℂ) • form r q a)*slash q:=by
 rw [←SS_from_variation hr]
 simp [SS,SC,Matrix.smul_mul]

@[simp] lemma shift_zero (q:X)(i:Fin 4):shift q i 0=q:=by funext k;simp [shift]

lemma D_derivative (r:ℝ)(q:X)(i:Fin 4):
 HasDerivAt (fun t:ℝ=>D r (shift q i t)) (2*q i) 0:=by
 simp_rw [shift_D]
 convert ((((hasDerivAt_id' (0:ℝ)).const_mul (2*q i)).const_add (D r q)).add
  ((hasDerivAt_id' (0:ℝ)).pow 2)) using 1 <;>simp [Pi.add_apply,Pi.pow_apply]
theorem profile_derivative {r:ℝ}(hr:0<r)(q:X)(i:Fin 4):
 HasDerivAt (fun t:ℝ=>profile r (shift q i t)) (slope r q i) 0:=by
 have H: D r (shift q i 0)^2≠0:=by rw [shift_zero];exact pow_ne_zero _ (dpos hr _).ne'
 apply (((hasDerivAt_const (0:ℝ) (-4*r^2)).div ((D_derivative r q i).pow 2) H)).congr_deriv
 simp only [Pi.pow_apply,shift_zero]
 unfold slope profile
 field_simp [(dpos hr q).ne']
 ring

lemma slash_shift (q:X)(i:Fin 4)(t:ℝ):
 slash (shift q i t)=slash q+t • sig i:=by
 ext a b
 fin_cases i <;>
 simp [slash,shift,Fin.sum_univ_four,Matrix.sum_apply,Matrix.smul_apply,Matrix.add_apply,
  RCLike.real_smul_eq_coe_mul (K:=ℂ),smul_eq_mul] <;>push_cast <;>ring

def dxMode (F:ℝ→X→Fin 3→M)(r:ℝ)(q:X)(a:Fin 3)(i:Fin 4):M:=
 fun j k=>deriv (fun t:ℝ=>F r (shift q i t) a j k) 0
theorem actual_SS_derivative {r:ℝ}(hr:0<r)(q:X)(a:Fin 3)(i:Fin 4):
 dxMode SS r q a i=slope r q i • qa a:=by
 ext j k
 exact ((profile_derivative hr q i).smul_const (qa a j k)).deriv

lemma numerator_shift (q:X)(a:Fin 3)(i:Fin 4)(t:ℝ):
 qa a*slash (shift q i t)=qa a*slash q+t • (qa a*sig i):=by
 rw [slash_shift,mul_add,Matrix.mul_smul]
lemma numerator_derivative (q:X)(a:Fin 3)(i:Fin 4)(j k:Fin 2):
 HasDerivAt (fun t:ℝ=>(qa a*slash (shift q i t)) j k) ((qa a*sig i) j k) 0:=by
 simp_rw [numerator_shift,Matrix.add_apply,Matrix.smul_apply]
 simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const ((qa a*sig i) j k)).const_add ((qa a*slash q) j k)

theorem actual_SC_derivative {r:ℝ}(hr:0<r)(q:X)(a:Fin 3)(i:Fin 4):
 dxMode SC r q a i=slope r q i • (qa a*slash q)+profile r q • (qa a*sig i):=by
 ext j k
 have h:= (profile_derivative hr q i).smul (numerator_derivative q a i j k)
 have E:(fun t:ℝ=>SC r (shift q i t) a j k)=
    ((fun t:ℝ=>profile r (shift q i t)) •
       (fun t:ℝ=>(qa a*slash (shift q i t)) j k)):=by funext t;rfl
 change deriv (fun t:ℝ=>SC r (shift q i t) a j k) 0=_
 rw [E,h.deriv,shift_zero]
 simp [Matrix.add_apply,Matrix.smul_apply,add_comm]

#print axioms SS_from_variation
#print axioms actual_SS_derivative
#print axioms actual_SC_derivative
end AdS5CFT4.SUSY.BPSTGaugino
