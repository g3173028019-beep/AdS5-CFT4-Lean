import AdS5CFT4.Protected.QuarterMixedXLap
/-! Actual three independent matrix coordinates for the nonextremal
quartic mixed operator triangle. Slot 2 carries the shared Y flavor;
slots 0 and 1 carry the independent two X bridges to the light source.
The Wick contraction is the original Gaussian creation adjoint. -/
noncomputable section
namespace AdS5CFT4.Protected.QuarterMixed
open Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative AdS5CFT4.Protected
open AdS5CFT4.Perturbative.BargmannTransport
abbrev Edge(N:ℕ):=Fin N×Fin N
abbrev Joint(N:ℕ):=MvPolynomial (Fin 3×Edge N) ℂ

def tagLeft(N:ℕ):Coord (Fin N)↪ Fin 3×Edge N where
 toFun a:=(if a.1 then 2 else 1,a.2)
 inj':=by
   rintro ⟨b,e⟩ ⟨c,f⟩ H
   have I:=congrArg Prod.fst H
   have J:=congrArg Prod.snd H
   change e=f at J
   cases b <;> cases c <;> norm_num at I <;> subst f <;>rfl

def tagRight(N:ℕ):Coord (Fin N)↪ Fin 3×Edge N where
 toFun a:=(if a.1 then 2 else 0,a.2)
 inj':=by
   rintro ⟨b,e⟩ ⟨c,f⟩ H
   have I:=congrArg Prod.fst H
   have J:=congrArg Prod.snd H
   change e=f at J
   cases b <;> cases c <;> norm_num at I <;> subst f <;>rfl

def Hx{N:ℕ}(e f:Edge N)(F:P N):P N:=pderiv (false,f) (pderiv (false,e) F)
def L{N:ℕ}(e f:Edge N)(F:P N):Joint N:=X (0,e)*(X (0,f)*rename (tagLeft N) F)
def R{N:ℕ}(g h:Edge N)(G:P N):Joint N:=X (1,g)*(X (1,h)*rename (tagRight N) G)
def actualQuartet{N:ℕ}(e f g h:Edge N)(F G:P N):ℂ:=Gaussian.inner (L e f F) (R g h G)

lemma right_derivative{N:ℕ}(e:Edge N)(G:P N):
 pderiv (0,e) (rename (tagRight N) G)=rename (tagRight N) (pderiv (false,e) G):=by
 have E:tagRight N (false,e)=(0,e):=rfl
 rw [←E,←pderiv_rename (tagRight N).injective]
lemma left_derivative{N:ℕ}(e:Edge N)(F:P N):
 pderiv (1,e) (rename (tagLeft N) F)=rename (tagLeft N) (pderiv (false,e) F):=by
 have E:tagLeft N (false,e)=(1,e):=rfl
 rw [←E,←pderiv_rename (tagLeft N).injective]

lemma lower_R{N:ℕ}(e g h:Edge N)(G:P N):
 pderiv (0,e) (R g h G)=R g h (pderiv (false,e) G):=by
 unfold R
 simp [pderiv_mul,pderiv_X,Pi.single_apply,right_derivative]

theorem actual_quartet_slots{N:ℕ}(e f g h:Edge N)(F G:P N):
 actualQuartet e f g h F G=
 Gaussian.inner (rename (tagLeft N) (Hx g h F)) (rename (tagRight N) (Hx e f G)):=by
 unfold actualQuartet L
 rw [actual_adjoint,lower_R,actual_adjoint,lower_R,←inner_conj]
 unfold R
 rw [actual_adjoint,left_derivative,actual_adjoint,left_derivative,inner_conj]
 rfl

theorem actual_quartet_sameY{N:ℕ}(e f g h:Edge N)(F G:P N)
 (H:rename (tagRight N) (Hx e f G)=rename (tagLeft N) (Hx e f G)):
 actualQuartet e f g h F G=Gaussian.inner (Hx g h F) (Hx e f G):=by
 rw [actual_quartet_slots,H,gaussian_rename_isometry (tagLeft N)]

#print axioms actual_quartet_slots
#print axioms actual_quartet_sameY
end AdS5CFT4.Protected.QuarterMixed
