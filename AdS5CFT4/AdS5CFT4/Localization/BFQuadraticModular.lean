import AdS5CFT4.Localization.BFQuadraticShear
import AdS5CFT4.Localization.BFFluxFourier
/-! True finite quadratic Fourier sum for the odd-level polarization:
the unnormalized (ST)^3 action on an arbitrary state is the actual
quadratic Gauss sum times S², with S²=N times reflection. The scalar
is retained, not suppressed as a charge-level group relation. -/
noncomputable section
open Complex ZMod Finset AddChar
namespace AdS5CFT4.Localization.BFQuadratic
open BFHeisenberg
variable {N:ℕ}[NeZero N]
def gauss(h:ZMod N):ℂ:=∑y:ZMod N,stdAddChar (-h*y^2)
def ST(h:ZMod N)(ψ:State N):State N:=Splus (Tphase h ψ)
lemma st_value(h:ZMod N)(ψ:State N)(x:ZMod N):
    ST h ψ x=∑y,stdAddChar (x*y-h*y^2)*ψ y:=by
  unfold ST Splus Tphase
  apply sum_congr rfl
  intro y _
  rw [←mul_assoc,←map_add_eq_mul]
  congr 1
  congr 1
  ring
lemma square_complete(h s y:ZMod N)(H:h+h=1):
    (y+s)*s-h*(y+s)^2=h*s^2-h*y^2:=by
  linear_combination -(y*s+s^2)*H
lemma gauss_shift(h s:ZMod N)(H:h+h=1):
    (∑y:ZMod N,stdAddChar (y*s-h*y^2))=stdAddChar (h*s^2)*gauss h:=by
  calc
    _=∑y:ZMod N,stdAddChar ((y+s)*s-h*(y+s)^2):=
      (Equiv.sum_comp (Equiv.addRight s) (fun y↦stdAddChar (y*s-h*y^2))).symm
    _=_:=by
      unfold gauss
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      rw [square_complete h s y H,sub_eq_add_neg,map_add_eq_mul]
      rw [show -(h*y^2)= -h*y^2 by ring]
lemma st_twice(h:ZMod N)(H:h+h=1)(ψ:State N)(x:ZMod N):
    ST h (ST h ψ) x=gauss h*∑z,stdAddChar (h*x^2+x*z)*ψ z:=by
  simp_rw [st_value,mul_sum]
  rw [sum_comm]
  calc
    _=∑z:ZMod N,stdAddChar (-h*z^2)*(∑y,stdAddChar (y*(x+z)-h*y^2))*ψ z:=by
      apply sum_congr rfl
      intro z _
      rw [mul_sum,sum_mul]
      apply sum_congr rfl
      intro y _
      simp only [←mul_assoc,←map_add_eq_mul]
      congr 1
      congr 1
      ring
    _=_:=by
      simp_rw [gauss_shift h _ H]
      apply sum_congr rfl
      intro z _
      have E:-h*z^2+h*(x+z)^2=h*x^2+x*z:=by linear_combination (x*z)*H
      rw [←E,map_add_eq_mul]
      ring
theorem st_thrice(h:ZMod N)(H:h+h=1)(ψ:State N)(x:ZMod N):
    ST h (ST h (ST h ψ)) x=(N:ℂ)*gauss h*ψ (-x):=by
  rw [st_twice h H]
  simp_rw [st_value,mul_sum]
  rw [sum_comm]
  calc
    _=gauss h*∑w:ZMod N,(stdAddChar (h*x^2-h*w^2)*
      (∑z,stdAddChar ((x+w)*z)))*ψ w:=by
      rw [mul_sum]
      apply sum_congr rfl
      intro w _
      rw [mul_sum,sum_mul,mul_sum]
      apply sum_congr rfl
      intro z _
      have P:(h*x^2+x*z)+(z*w-h*w^2)=(h*x^2-h*w^2)+(x+w)*z:=by ring
      rw [←mul_assoc (stdAddChar (h*x^2+x*z)),←map_add_eq_mul,P,map_add_eq_mul]
    _=_:=by
      simp_rw [BFFluxFourier.one_dim_char]
      rw [sum_eq_single (-x)]
      · rw [add_neg_cancel,if_pos rfl]
        rw [show h*x^2-h*(-x)^2=0 by ring,map_zero_eq_one,one_mul]
        ring
      · intro w _ W
        have E:x+w≠0:=by intro Z;apply W;linear_combination Z
        simp [E]
      · simp
lemma Splus_square(ψ:State N)(x:ZMod N):Splus (Splus ψ) x=(N:ℂ)*ψ (-x):=by
  unfold Splus
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _=∑w:ZMod N,(∑z:ZMod N,stdAddChar ((x+w)*z))*ψ w:=by
      apply sum_congr rfl
      intro w _
      rw [sum_mul]
      apply sum_congr rfl
      intro z _
      rw [←mul_assoc,←map_add_eq_mul]
      congr 1
      congr 1
      ring
    _=_:=by
      simp_rw [BFFluxFourier.one_dim_char]
      rw [sum_eq_single (-x)]
      · simp
      · intro w _ W
        have E:x+w≠0:=by intro Z;apply W;linear_combination Z
        simp [E]
      · simp
theorem projective_relation(h:ZMod N)(H:h+h=1)(ψ:State N)(x:ZMod N):
    ST h (ST h (ST h ψ)) x=gauss h*Splus (Splus ψ) x:=by
  rw [st_thrice h H,Splus_square]
  ring
#print axioms gauss_shift
#print axioms projective_relation
end AdS5CFT4.Localization.BFQuadratic
