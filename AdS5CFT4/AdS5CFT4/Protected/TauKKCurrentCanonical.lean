import AdS5CFT4.Protected.TauKKCurrentMetric
import AdS5CFT4.Protected.TauKKCurrentNormalized
/-! Assemble the measured original angular kinetic factor and its
literal derivative in the geometric source. The norm factor is
canceled by canonical scaling, so no adjustment to match the
independent R-current Ward coefficient is introduced. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.TauCurrent
open Complex RoundFive PenroseSphere MeasureTheory
open scoped ComplexConjugate

def angularNorm(k:ℕ):ℝ:=2*Real.pi^3/(((k:ℝ)+1)*(k+2))
lemma angular_positive(k:ℕ):0<angularNorm k:=by unfold angularNorm;positivity
lemma angular_cast(k:ℕ):(angularNorm k:ℂ)=2*(Real.pi:ℂ)^3/((k+1:ℕ)*(k+2:ℕ)):=by
 unfold angularNorm
 push_cast
 ring

def canon(P:ℝ)(k:ℕ):ℝ:=(Real.sqrt (P*angularNorm k))⁻¹
lemma canon_sq{P:ℝ}(hP:0<P)(k:ℕ):P*angularNorm k*(canon P k)^2=1:=by
 have h:0<P*angularNorm k:=mul_pos hP (angular_positive k)
 unfold canon
 rw [inv_pow,Real.sq_sqrt h.le,mul_inv_cancel₀ h.ne']

def density(P:ℝ)(k:ℕ)(f d g e:ℂ)(B:ℝ):ℂ:=
 (P:ℂ)*(∫ s:S,conj (horizontal k s.val B ((canon P k:ℂ)*f) ((canon P k:ℂ)*d))*
 horizontal k s.val B ((canon P k:ℂ)*g) ((canon P k:ℂ)*e) ∂angular)

theorem true_canonical_density{P:ℝ}(hP:0<P)(k:ℕ)(f d g e:ℂ)(B:ℝ):
 density P k f d g e B=conj (d-(B:ℂ)*I*(k:ℂ)*f)*(e-(B:ℂ)*I*(k:ℂ)*g):=by
 rw [density,true_measured_charge,←angular_cast]
 have H:((P:ℂ)*(angularNorm k:ℂ)*(canon P k:ℂ)^2)=1:=by exact_mod_cast canon_sq hP k
 have E(x y:ℂ):(canon P k:ℂ)*x-(B:ℂ)*I*(k:ℂ)*((canon P k:ℂ)*y)=
   (canon P k:ℂ)*(x-(B:ℂ)*I*(k:ℂ)*y):=by ring
 rw [E,E,map_mul,Complex.conj_ofReal]
 calc _=((P:ℂ)*(angularNorm k:ℂ)*(canon P k:ℂ)^2)*
     conj (d-(B:ℂ)*I*(k:ℂ)*f)*(e-(B:ℂ)*I*(k:ℂ)*g):=by ring
      _=_:=by rw [H,one_mul]

theorem actual_canonical_charge{P:ℝ}(hP:0<P)(k:ℕ)(f d g e:ℂ):
 deriv (density P k f d g e) 0=
 I*(k:ℂ)*(conj f*e-conj d*g):=by
 rw [show density P k f d g e=(fun B:ℝ=>conj (d-(B:ℂ)*I*(k:ℂ)*f)*(e-(B:ℂ)*I*(k:ℂ)*g)) from funext (true_canonical_density hP k f d g e)]
 exact actual_cubic k f d g e

#print axioms true_canonical_density
#print axioms actual_canonical_charge
end AdS5CFT4.Protected.KK.TauCurrent
