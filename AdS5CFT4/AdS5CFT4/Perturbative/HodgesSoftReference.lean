import AdS5CFT4.Perturbative.MHVSoftKinematics

/-! Physical positive-helicity holomorphic soft
graviton on a momentum-conserving hard MHV configuration.
Use the actual independently proved spinor Cramer recoil
of the gluon sector with the opposite ε displacement to
make the full momentum-conserving family. The gravitational
leading factor is the actual Weinberg spinor contraction,
with independent reference-spinor cancellation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HodgesSoft
open Finset AdS5CFT4.SUSY AdS5CFT4.Perturbative.Dual MHVSoft
open scoped BigOperators
variable {n:ℕ}

def hardDotted(u v:Fin n→Weyl)(s t:Weyl)(l r:Fin n)(ε:ℂ):Fin n→Weyl:=
  recoilV u v s t l r (-ε)
def fullDotted(u v:Fin n→Weyl)(s t:Weyl)(l r:Fin n)(ε:ℂ):Fin (n+1)→Weyl:=
  appendLeg (hardDotted u v s t l r ε) t

theorem recoil_cancel(u v:Fin n→Weyl)(s t:Weyl)(l r:Fin n)(ε:ℂ):
    recoilV u (hardDotted u v s t l r ε) s t l r ε=v:=by
  funext i α
  simp only [hardDotted,recoilV]
  split_ifs <;>ring

theorem whole_soft_momentum(u v:Fin n→Weyl)(s t:Weyl)(l r:Fin n)
    (H:angle (u l) (u r)≠0)(ε:ℂ)(P:∀α d,Ward.totalP u v α d=0)(α d:Fin 2):
    Ward.totalP (softU u s ε) (fullDotted u v s t l r ε) α d=0:=by
  have T:=actual_recoil_totalP u (hardDotted u v s t l r ε) s t l r H ε α d
  rw [recoil_cancel] at T
  exact T.symm.trans (P α d)

theorem hardDotted_zero(u v:Fin n→Weyl)(s t:Weyl)(l r:Fin n):
    hardDotted u v s t l r 0=v:=by
  funext i α
  simp [hardDotted,recoilV]

def refWeight (u x y:Weyl):ℂ:=angle u x*angle u y
def softWeight(u v:Fin n→Weyl)(s t x y:Weyl):ℂ:=
  ∑j:Fin n,angle t (v j)/angle s (u j)*refWeight (u j) x y/refWeight s x y

theorem measured_totalP_contraction(u v:Fin n→Weyl)(t y:Weyl)
    (P:∀α d,Ward.totalP u v α d=0):
    (∑i:Fin n,angle t (v i)*angle (u i) y)=0:=by
  have H(a d:Fin 2):(∑i:Fin n,u i a*v i d)=0:=P a d
  calc
    _=t 0*y 1*(∑i:Fin n,u i 0*v i 1)-t 0*y 0*(∑i:Fin n,u i 1*v i 1)-
      t 1*y 1*(∑i:Fin n,u i 0*v i 0)+t 1*y 0*(∑i:Fin n,u i 1*v i 0):=by
      simp only [mul_sum,←sum_sub_distrib,←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      unfold angle
      ring
    _=_:=by rw [H,H,H,H];ring

theorem soft_reference_left(u v:Fin n→Weyl)(s t x x' y:Weyl)
    (H:∀i,angle s (u i)≠0)(X:angle s x≠0)(X':angle s x'≠0)(Y:angle s y≠0)
    (P:∀α d,Ward.totalP u v α d=0):
    softWeight u v s t x y=softWeight u v s t x' y:=by
  have E:softWeight u v s t x y-softWeight u v s t x' y=
      -(angle x x'/(angle s x*angle s x'*angle s y))*
      (∑i:Fin n,angle t (v i)*angle (u i) y):=by
    unfold softWeight refWeight
    rw [←sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    field_simp [H i,X,X',Y]
    unfold angle
    ring
  rw [measured_totalP_contraction u v t y P,mul_zero] at E
  exact sub_eq_zero.mp E

theorem soft_reference_flip(u v:Fin n→Weyl)(s t x y:Weyl):
    softWeight u v s t x y=softWeight u v s t y x:=by simp [softWeight,refWeight,mul_comm]

theorem soft_reference_independent(u v:Fin n→Weyl)(s t x x' y y':Weyl)
    (H:∀i,angle s (u i)≠0)(X:angle s x≠0)(X':angle s x'≠0)
    (Y:angle s y≠0)(Y':angle s y'≠0)(P:∀α d,Ward.totalP u v α d=0):
    softWeight u v s t x y=softWeight u v s t x' y':=by
  rw [soft_reference_left u v s t x x' y H X X' Y P,
      soft_reference_flip u v s t x' y,
      soft_reference_left u v s t y y' x' H Y Y' X' P,
      soft_reference_flip u v s t y' x']

#print axioms whole_soft_momentum
#print axioms soft_reference_independent
end AdS5CFT4.Perturbative.HodgesSoft
