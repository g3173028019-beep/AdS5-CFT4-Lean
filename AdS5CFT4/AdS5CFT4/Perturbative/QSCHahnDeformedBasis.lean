import AdS5CFT4.Perturbative.QSCHahnPolynomial
/-! Actual continuous-Hahn deformations for the next-order
length-two Baxter equation. Two independent directions d,e
vary the coefficient of x-shifts and the constant backward
difference. d=1,e=0 reproduces source 0810.0691 Eq.(3.8),
d=0,e=1 is Eq.(3.11) in the squared deformation parameter.
The finite terminating coefficient recursion is derived from
the true rising-factorial difference operator, not input
as an unproved deformed hypergeometric equation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Complex Finset

def crossOp(f:ℂ→ℂ)(x:ℂ):ℂ:=x*(f (x+1)-f x)-(x-1)*(f (x-1)-f x)
def backwardOp(f:ℂ→ℂ)(x:ℂ):ℂ:=f (x-1)-f x
def deformOp(d e z:ℂ)(f:ℂ→ℂ)(x:ℂ):ℂ:=
  D f x+d*z*crossOp f x-e*z*backwardOp f x

def deformEigenvalue(d z:ℂ)(S:ℕ):ℂ:=(S:ℂ)*((S:ℂ)+1+2*d*z)
def deformLower(d e z:ℂ)(n:ℕ):ℂ:=(n:ℂ)*((n:ℂ)^2+d*z*n-e*z)

theorem deform_add(d e z:ℂ)(f g:ℂ→ℂ)(x:ℂ):
    deformOp d e z (fun y=>f y+g y) x=deformOp d e z f x+deformOp d e z g x:=by
  unfold deformOp crossOp backwardOp D
  ring

theorem deform_scale(d e z c:ℂ)(f:ℂ→ℂ)(x:ℂ):
    deformOp d e z (fun y=>c*f y) x=c*deformOp d e z f x:=by
  unfold deformOp crossOp backwardOp D
  ring

theorem cross_basis(n:ℕ)(x:ℂ):
    crossOp (rising (n+1)) x=2*((n:ℂ)+1)*rising (n+1) x-((n:ℂ)+1)^2*rising n x:=by
  have A:=diff_up n x
  have B:=diff_down n x
  have H:=shifted_up n x
  unfold crossOp
  rw [A,B]
  calc
    _=((n:ℂ)+1)*rising (n+1) x-(x-1)*(-((n:ℂ)+1)*rising n x):=by rw [H];ring
    _=_:=by rw [rising_succ n];ring

theorem deform_zero(d e z x:ℂ):deformOp d e z (rising 0) x=0:=by
  simp [deformOp,crossOp,backwardOp,D,rising]

theorem deform_basis(d e z:ℂ)(n:ℕ)(x:ℂ):
    deformOp d e z (rising (n+1)) x=
      deformEigenvalue d z (n+1)*rising (n+1) x-
        deformLower d e z (n+1)*rising n x:=by
  unfold deformOp backwardOp deformEigenvalue deformLower
  rw [Dbasis,cross_basis,diff_down]
  push_cast
  ring

-- The coefficient normalization multiplies the independently checked
-- unperturbed terminating _3F_2 by the exact finite ratios of the
-- deformed rising parameters. The denominator momenta are explicit.
def factor(d e z:ℂ)(S n:ℕ):ℂ :=
  (1+2*d*z/((S:ℂ)+n+1))/(1+d*z/((n:ℂ)+1)-e*z/((n:ℂ)+1)^2)

def deformCoeff(d e z:ℂ)(S n:ℕ):ℂ :=
  coefficient S n*∏ k∈range n,factor d e z S k

def RegularDeform(d e z:ℂ)(S:ℕ):Prop :=
  ∀ n<S,1+d*z/((n:ℂ)+1)-e*z/((n:ℂ)+1)^2≠0

theorem deformCoeff_zero(d e:ℂ)(S n:ℕ):deformCoeff d e 0 S n=coefficient S n:=by
  simp [deformCoeff,factor]

private theorem factor_algebra (A B V d e z:ℂ) (hA:A≠0) (hB:B≠0) (hV:V≠0)
    (h: A^2+d*z*A-e*z=V):
    ((1+2*d*z/B)/(1+d*z/A-e*z/A^2))*(A*(A^2+d*z*A-e*z))=
      A^3*((B+2*d*z)/B):=by
  have T:1+d*z/A-e*z/A^2=V/A^2:=by
    field_simp [hA]
    linear_combination h
  rw [h,T]
  field_simp [hA,hB,hV]
  <;>ring

theorem deform_recurrence(d e z:ℂ)(S n:ℕ)(H:RegularDeform d e z S)(hn:n<S):
    deformCoeff d e z S (n+1)*deformLower d e z (n+1)=
      deformCoeff d e z S n*((n:ℂ)-S)*((n:ℂ)+S+1+2*d*z):=by
  have Z:((n:ℂ)+1)≠0:=by exact_mod_cast Nat.succ_ne_zero n
  have W:((S:ℂ)+n+1)≠0:=by exact_mod_cast (show S+n+1≠0 by omega)
  have R:=H n hn
  have L:((n:ℂ)+1)^2+d*z*((n:ℂ)+1)-e*z≠0:=by
    intro Q
    apply R
    field_simp [Z]
    linear_combination Q
  have X:factor d e z S n*deformLower d e z (n+1)=
      ((n:ℂ)+1)^3*(((S:ℂ)+n+1+2*d*z)/((S:ℂ)+n+1)):=by
    unfold factor deformLower
    push_cast
    exact factor_algebra ((n:ℂ)+1) ((S:ℂ)+n+1)
      (((n:ℂ)+1)^2+d*z*((n:ℂ)+1)-e*z) d e z Z W L rfl
  unfold deformCoeff
  rw [prod_range_succ]
  calc
    _=(coefficient S (n+1)*((n:ℂ)+1)^3)*
        (∏ k∈range n,factor d e z S k)*(((S:ℂ)+n+1+2*d*z)/((S:ℂ)+n+1)):=by
      -- Associate only the local factor before using its proved value.
      calc
        _=coefficient S (n+1)*(∏ k∈range n,factor d e z S k)*
          (factor d e z S n*deformLower d e z (n+1)):=by ring
        _=_:=by rw [X];ring
    _=_:=by rw [recurrence];field_simp [W];ring

def deformPartial(d e z:ℂ)(S K:ℕ)(x:ℂ):ℂ:=
  ∑n∈range (K+1),deformCoeff d e z S n*rising n x
def deformF(d e z:ℂ)(S:ℕ):ℂ→ℂ:=deformPartial d e z S S

theorem deformF_zero(d e:ℂ)(S:ℕ)(x:ℂ):deformF d e 0 S x=f S x:=by
  simp [deformF,deformPartial,f,partialF,deformCoeff_zero]

theorem deformPartial_succ(d e z:ℂ)(S K:ℕ)(x:ℂ):
    deformPartial d e z S (K+1) x=deformPartial d e z S K x+
      deformCoeff d e z S (K+1)*rising (K+1) x:=by
  simp [deformPartial,sum_range_succ]

theorem actual_deform_partial(d e z:ℂ)(S K:ℕ)(H:RegularDeform d e z S)(h:K≤S)(x:ℂ):
    deformOp d e z (deformPartial d e z S K) x-
      deformEigenvalue d z S*deformPartial d e z S K x=
      (deformEigenvalue d z K-deformEigenvalue d z S)*deformCoeff d e z S K*rising K x:=by
  induction K with
  | zero=>
    simp [deformPartial,deformCoeff,coefficient,deformEigenvalue,deformOp,crossOp,backwardOp,D,rising]
  | succ K ih=>
    have E:deformPartial d e z S (K+1)=
      (fun y=>deformPartial d e z S K y+deformCoeff d e z S (K+1)*rising (K+1) y):=
      funext (deformPartial_succ d e z S K)
    rw [E,deform_add,deform_scale,deform_basis]
    have F:=ih (by omega)
    have R:=deform_recurrence d e z S K H (by omega)
    unfold deformEigenvalue at F ⊢
    push_cast
    linear_combination F-rising K x*R

theorem actual_deformed_hahn(d e z:ℂ)(S:ℕ)(H:RegularDeform d e z S)(x:ℂ):
    deformOp d e z (deformF d e z S) x=deformEigenvalue d z S*deformF d e z S x:=by
  apply sub_eq_zero.mp
  simpa [deformF] using actual_deform_partial d e z S S H le_rfl x

end AdS5CFT4.Perturbative.QSC.Hahn
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.actual_deformed_hahn
