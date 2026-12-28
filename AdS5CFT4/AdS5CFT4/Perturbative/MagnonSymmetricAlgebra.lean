import AdS5CFT4.Perturbative.MagnonSymmetricOscillators

/-! # Full deformed su(2|2) brackets on graded symmetric polynomials

All four Q and all four S operators are now genuine first-order differential
operators on the entire Bose/Fermi polynomial, not independent 4×4 blocks
at each occupation. Their scalar central element is the total degree
operator; the normal bosonic SU(2) and fermionic SU(2) actions are the
traceless flavor transfers. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.SymmetricOsc
open MvPolynomial
set_option linter.unusedSimpArgs false

def op (a b : ℂ) (i j k l : Bool) (f : Wave) :=lin a b (Aop i j f) (Bop k l f)
def mix (i a j b : Bool) (f : Wave) (x y : Bool):=kr a b*fer i j f x y+kr i j*bos b a f x y
theorem elementary (a b c d : ℂ) (i j k l I J K L : Bool) (f : Wave) (x y : Bool) :
    op a b i j k l (op c d I J K L f) x y+op c d I J K L (op a b i j k l f) x y=
    C a*C d*mix i j L K f x y+C c*C b*mix I J l k f x y:=by
  simp only [op,A_lin,B_lin,lin]
  calc _=C a*C c*(Aop i j (Aop I J f) x y+Aop I J (Aop i j f) x y)+
            C b*C d*(Bop k l (Bop K L f) x y+Bop K L (Bop k l f) x y)+
            C a*C d*(Aop i j (Bop K L f) x y+Bop K L (Aop i j f) x y)+
            C c*C b*(Aop I J (Bop k l f) x y+Bop k l (Aop I J f) x y):=by ring
       _=_:=by rw [anti_A,anti_B,mixed_AB,mixed_AB];simp [mix]

def qop (a b : ℂ) (i j : Bool) :=op a (b*sg i*sg j) i j (!j) (!i)
def sop (c d : ℂ) (j i : Bool) :=op (c*sg j*sg i) d (!i) (!j) j i

theorem QQoperator (a b : ℂ) (i j k l : Bool) (f : Wave) (x y : Bool) :
    qop a b i j (qop a b k l f) x y+qop a b k l (qop a b i j f) x y=
      C (a*b*eps i k*eps j l)*num f x y:=by
  rw [qop,qop,elementary]
  cases i <;>cases j <;>cases k <;>cases l <;>simp [mix,num,eps,kr,sg] <;>ring

theorem SSoperator (c d : ℂ) (i j k l : Bool) (f : Wave) (x y : Bool) :
    sop c d i j (sop c d k l f) x y+sop c d k l (sop c d i j f) x y=
      C (c*d*eps i k*eps j l)*num f x y:=by
  rw [sop,sop,elementary]
  cases i <;>cases j <;>cases k <;>cases l <;>simp [mix,num,eps,kr,sg] <;>ring

def even2 (n e : ℂ) (i j k l : Bool) (f : Wave) (x y : Bool):=
 C n*(kr i k*(2*bos l j f x y-kr j l*(bos false false f x y+bos true true f x y))+
 kr j l*(2*fer i k f x y-kr i k*(fer false false f x y+fer true true f x y)))+
 kr i k*kr j l*C e*num f x y

theorem QSoperator (a b c d : ℂ) (i j k l : Bool) (f : Wave) (x y : Bool) :
    2*(qop a b i j (sop c d l k f) x y+sop c d l k (qop a b i j f) x y)=
    even2 (a*d-b*c) (a*d+b*c) i j k l f x y:=by
  rw [qop,sop,elementary]
  cases i <;>cases j <;>cases k <;>cases l <;>simp [mix,num,even2,kr,sg] <;>ring

end AdS5CFT4.Perturbative.MagnonRep.SymmetricOsc
#print axioms AdS5CFT4.Perturbative.MagnonRep.SymmetricOsc.QSoperator
