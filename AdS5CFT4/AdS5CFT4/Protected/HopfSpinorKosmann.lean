import AdS5CFT4.Protected.HopfSpinorPauliCore
import AdS5CFT4.SUSY.SchurIIBTensorSpinor
/-! Actual spinorial Lie derivative along the unit circle isometry.
The Kosmann ∇K correction on horizontal Clifford slots cancels
the *same* vertical spin connection whose contribution was retained
in the metric Pauli term. Thus in a circle-invariant orthonormal
lift the coefficient derivative is the actual spinorial charge,
rather than a scalar-frequency assumption. -/
noncomputable section
namespace AdS5CFT4.Protected.Dilatino.Hopf
open Matrix Finset AdS5CFT4.Moduli.CircleKK
open AdS5CFT4.SUSY.IIBSpin
open scoped Classical BigOperators
variable {ι:Type*}[Fintype ι]

/-- Actual ∇_a K_b, for the unit vertical Killing field. -/
def killingGradient(η:ι→ℝ)(F:ι→ι→ℝ)(a b:ι):ℝ:=
 sg η (.inl b)*koszulRaised η F (.inl a) vertical (.inl b)

theorem actual_Kosmann_gradient(η:ι→ℝ)(F:ι→ι→ℝ)(hη:∀a,(η a)^2=1)(hF:∀a b,F a b= -F b a)
 (a b:ι):killingGradient η F a b=F a b/2:=by
 unfold killingGradient
 rw [true_koszul η F hη hF]
 change η b*(η b*F a b/2)=_
 exact etaCancel η F hη a b

def kosmannCorrection(η:ι→ℝ)(F:ι→ι→ℝ)(G:Lift ι→M32):M32:=
 (1/4:ℂ) • ∑a:ι,∑b:ι,(killingGradient η F a b:ℂ) • (G (.inl a)*G (.inl b))

theorem actual_kosmann_correction(η:ι→ℝ)(F:ι→ι→ℝ)(G:Lift ι→M32)
 (hη:∀a,(η a)^2=1)(hF:∀a b,F a b= -F b a):
 kosmannCorrection η F G=(1/8:ℂ) • ∑a:ι,∑b:ι,(F a b:ℂ) • (G (.inl a)*G (.inl b)):=by
 unfold kosmannCorrection
 simp_rw [actual_Kosmann_gradient η F hη hF]
 calc
  _=(1/4:ℂ) • ∑a:ι,∑b:ι,(1/2:ℂ) • ((F a b:ℂ) • (G (.inl a)*G (.inl b))) :=by
   congr 1
   apply sum_congr rfl
   intro a _
   apply sum_congr rfl
   intro b _
   push_cast
   module
  _=_:=by simp_rw [←Finset.smul_sum];rw [smul_smul];norm_num

theorem actual_Kosmann_cancellation(η:ι→ℝ)(F:ι→ι→ℝ)(G:Lift ι→M32)
 (hη:∀a,(η a)^2=1)(hF:∀a b,F a b= -F b a):
 spinConnection η F G vertical+kosmannCorrection η F G=0:=by
 rw [vertical_spin η F G hη hF,actual_kosmann_correction η F G hη hF,←add_smul]
 norm_num

/-- The dimensionless Hopf coordinate generator is L times the
unit physical vertical frame direction. The original Kosmann
generator evaluated on a genuine coefficient jet is ∂_φ. -/
def spinLie(L:ℝ)(η:ι→ℝ)(F:ι→ι→ℝ)(G:Lift ι→M32)(v dφ:V32):V32:=
 (L:ℂ) • ((1/(L:ℂ)) • dφ+spinConnection η F G vertical *ᵥ v+
   kosmannCorrection η F G *ᵥ v)

theorem actual_spinLie{L:ℝ}(hL:0<L)(η:ι→ℝ)(F:ι→ι→ℝ)(G:Lift ι→M32)
 (hη:∀a,(η a)^2=1)(hF:∀a b,F a b= -F b a)(v dφ:V32):
 spinLie L η F G v dφ=dφ:=by
 unfold spinLie
 rw [add_assoc,←Matrix.add_mulVec,actual_Kosmann_cancellation η F G hη hF,Matrix.zero_mulVec,add_zero,smul_smul]
 have Q:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
 rw [mul_one_div,div_self Q,one_smul]

#print axioms actual_Kosmann_gradient
#print axioms actual_Kosmann_cancellation
#print axioms actual_spinLie
end AdS5CFT4.Protected.Dilatino.Hopf
