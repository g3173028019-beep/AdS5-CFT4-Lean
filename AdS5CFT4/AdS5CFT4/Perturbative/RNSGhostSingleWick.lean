import AdS5CFT4.Perturbative.RNSGhostDoubleWick

/-! Single-contraction singular OPE. One uncontracted field
remains at z, the other at w, so the coefficient of a pole r
is its local Taylor jet of order (contracted pole - r).
The arbitrary jet argument is the evaluated normal-ordered
: (∂^i B)(∂^j C) : at w, not an assumed stress-tensor OPE.
Wick and Taylor for the free chiral fields are physical inputs. -/
noncomputable section
namespace AdS5CFT4.Perturbative.RNS
open Finset

def ghostNest(odd:Bool)(a b:Fin 2)(r:ℕ)(J:ℕ→ℕ→ℂ):ℂ:=
  let q:=1+a.val+(1-b.val)
  let k:=q-r
  if r≤q then
    moveSign odd 0 3*fermionSign odd*
    firstOrderCoeff odd true*derivativeFactor a.val (1-b.val)*
    J b.val (1-a.val+k)/(k.factorial:ℂ)
  else 0

def ghostAdjacent(odd:Bool)(a b:Fin 2)(r:ℕ)(J:ℕ→ℕ→ℂ):ℂ:=
  let q:=1+(1-a.val)+b.val
  let k:=q-r
  if r≤q then
    moveSign odd 1 2*
    firstOrderCoeff odd false*derivativeFactor (1-a.val) b.val*
    J (a.val+k) (1-b.val)/(k.factorial:ℂ)
  else 0

def ghostSingle(odd:Bool)(h:ℂ)(r:ℕ)(J:ℕ→ℕ→ℂ):ℂ:=
  ∑ a:Fin 2,∑ b:Fin 2,ghostTWeight h a*ghostTWeight h b*
    (ghostNest odd a b r J+ghostAdjacent odd a b r J)

def ghostStressDerivative(h:ℂ)(J:ℕ→ℕ→ℂ):ℂ:=
  ghostStress h (fun i j=>J (i+1) j+J i (j+1))

theorem third_pole_zero(odd:Bool)(h:ℂ)(J:ℕ→ℕ→ℂ):
    ghostSingle odd h 3 J=0:=by
  cases odd <;>norm_num [ghostSingle,ghostNest,ghostAdjacent,ghostTWeight,
    firstOrderCoeff,derivativeFactor,move_sign_pow,fermionSign,Fin.sum_univ_two] <;>ring

theorem second_pole(odd:Bool)(h:ℂ)(J:ℕ→ℕ→ℂ):
    ghostSingle odd h 2 J=2*ghostStress h J:=by
  cases odd <;>norm_num [ghostSingle,ghostNest,ghostAdjacent,ghostTWeight,
    firstOrderCoeff,derivativeFactor,move_sign_pow,fermionSign,Fin.sum_univ_two,
    ghostStress] <;>ring

theorem first_pole(odd:Bool)(h:ℂ)(J:ℕ→ℕ→ℂ):
    ghostSingle odd h 1 J=ghostStressDerivative h J:=by
  cases odd <;>norm_num [ghostSingle,ghostNest,ghostAdjacent,ghostTWeight,
    firstOrderCoeff,derivativeFactor,move_sign_pow,fermionSign,Fin.sum_univ_two,
    ghostStressDerivative,ghostStress] <;>ring

theorem no_higher_single(odd:Bool)(h:ℂ)(r:ℕ)(hr:3<r)(J:ℕ→ℕ→ℂ):
    ghostSingle odd h r J=0:=by
  unfold ghostSingle
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  have N:¬r≤1+a.val+(1-b.val):=by omega
  have A:¬r≤1+(1-a.val)+b.val:=by omega
  simp [ghostNest,ghostAdjacent,N,A]

/-- Ward identity of the actual first-order B,C currents.
The coefficients are expanded directly from T_BC contraction
with an external field. B has weight h and C weight 1-h. -/
def externalB(odd:Bool)(a:Fin 2)(r:ℕ)(J:ℕ→ℂ):ℂ:=
  let q:=1+(1-a.val)
  let k:=q-r
  if r≤q then
    firstOrderCoeff odd false*derivativeFactor (1-a.val) 0*J (a.val+k)/(k.factorial:ℂ)
  else 0

def externalC(odd:Bool)(a:Fin 2)(r:ℕ)(J:ℕ→ℂ):ℂ:=
  let q:=1+a.val
  let k:=q-r
  if r≤q then
    moveSign odd 0 2*firstOrderCoeff odd true*derivativeFactor a.val 0*
      J (1-a.val+k)/(k.factorial:ℂ)
  else 0

def actualWardB(odd:Bool)(h:ℂ)(r:ℕ)(J:ℕ→ℂ):ℂ:=
  ∑ a:Fin 2,ghostTWeight h a*externalB odd a r J
def actualWardC(odd:Bool)(h:ℂ)(r:ℕ)(J:ℕ→ℂ):ℂ:=
  ∑ a:Fin 2,ghostTWeight h a*externalC odd a r J

theorem measured_weights(odd:Bool)(h:ℂ)(J:ℕ→ℂ):
    actualWardB odd h 2 J=h*J 0 ∧ actualWardB odd h 1 J=J 1 ∧
    actualWardC odd h 2 J=(1-h)*J 0 ∧ actualWardC odd h 1 J=J 1:=by
  cases odd <;>norm_num [actualWardB,actualWardC,ghostTWeight,externalB,externalC,
    firstOrderCoeff,derivativeFactor,move_sign_pow,fermionSign,Fin.sum_univ_two] <;>
    ring

def ghostSingularOPE(odd:Bool)(h z w:ℂ)(J:ℕ→ℕ→ℂ):ℂ:=
  ghostDouble odd h z w+∑r:Fin 3,ghostSingle odd h (r.val+1) J*pole (r.val+1) z w

theorem measured_ghost_OPE(odd:Bool)(h z w:ℂ)(J:ℕ→ℕ→ℂ):
    ghostSingularOPE odd h z w J=fermionSign odd*(6*h^2-6*h+1)*pole 4 z w+
      2*ghostStress h J*pole 2 z w+ghostStressDerivative h J*pole 1 z w:=by
  unfold ghostSingularOPE
  rw [actual_double_pole,measured_ghost_double_coeff]
  simp [Fin.sum_univ_succ,third_pole_zero,second_pole,first_pole]
  ring

#print axioms measured_weights
#print axioms measured_ghost_OPE
end AdS5CFT4.Perturbative.RNS
