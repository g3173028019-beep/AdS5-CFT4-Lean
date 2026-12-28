import AdS5CFT4.Perturbative.MagnonTensorHermitian

/-! Actual creation paths from the highest two-boson vector
for the generic braided two-site residual supermodule.
All actions are calculated on the original finite graded
basis, not a presumed long-multiplet dimension argument. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Intertwining
open Complex

def ket(x y:Ix):Tensor:=fun v w=>if v=x ∧ w=y then 1 else 0
def bos(i:Bool):Ix:=(false,i)
def fer(i:Bool):Ix:=(true,i)

def tensorQ(a b A B U:ℂ)(i j:Bool):Tensor→Tensor:=
  braided U (qmap a b i j) (qmap A B i j)
def tensorS(c d C D U:ℂ)(j i:Bool):Tensor→Tensor:=
  braided U⁻¹ (smap c d j i) (smap C D j i)

theorem q_top(a b A B U:ℂ)(i:Bool):
    tensorQ a b A B U i false (ket (bos false) (bos false))=
      a•ket (fer i) (bos false)+(U*A)•ket (bos false) (fer i):=by
  funext x y
  rcases x with ⟨p,r⟩;rcases y with ⟨q,s⟩
  cases i <;>cases p <;>cases q <;>cases r <;>cases s <;>
    simp [tensorQ,ket,bos,fer,braided,qmap,δ,sg,Pi.smul_apply,Pi.add_apply] <;>ring

theorem s_top(c d C D U:ℂ)(i:Bool):
    tensorS c d C D U true (!i) (ket (bos false) (bos false))=
      (sg i*c)•ket (fer i) (bos false)+(sg i*U⁻¹*C)•ket (bos false) (fer i):=by
  funext x y
  rcases x with ⟨p,r⟩;rcases y with ⟨q,s⟩
  cases i <;>cases p <;>cases q <;>cases r <;>cases s <;>
    simp [tensorS,ket,bos,fer,braided,smap,δ,sg,Pi.smul_apply,Pi.add_apply] <;>ring

theorem q_cross(a b A B U:ℂ)(i:Bool):
    tensorQ a b A B U (!i) false (ket (fer i) (bos false))=
      (-b*sg i)•ket (bos true) (bos false)+(-U*A)•ket (fer i) (fer (!i)):=by
  funext x y
  rcases x with ⟨p,r⟩;rcases y with ⟨q,s⟩
  cases i <;>cases p <;>cases q <;>cases r <;>cases s <;>
    simp [tensorQ,ket,bos,fer,braided,qmap,δ,sg,Pi.smul_apply,Pi.add_apply] <;>ring

theorem s_cross(c d C D U:ℂ)(i:Bool):
    tensorS c d C D U true i (ket (fer i) (bos false))=
      d•ket (bos true) (bos false)+(U⁻¹*C*sg i)•ket (fer i) (fer (!i)):=by
  funext x y
  rcases x with ⟨p,r⟩;rcases y with ⟨q,s⟩
  cases i <;>cases p <;>cases q <;>cases r <;>cases s <;>
    simp [tensorS,ket,bos,fer,braided,smap,δ,sg,Pi.smul_apply,Pi.add_apply] <;>ring

theorem s_cross_reverse(c d C D U:ℂ)(i:Bool):
    tensorS c d C D U true i (ket (bos false) (fer i))=
      (-c*sg i)•ket (fer (!i)) (fer i)+(U⁻¹*D)•ket (bos false) (bos true):=by
  funext x y
  rcases x with ⟨p,r⟩;rcases y with ⟨q,s⟩
  cases i <;>cases p <;>cases q <;>cases r <;>cases s <;>
    simp [tensorS,ket,bos,fer,braided,smap,δ,sg,Pi.smul_apply,Pi.add_apply] <;>ring

theorem q_mixed_left(a b A B U:ℂ)(i:Bool):
    tensorQ a b A B U i false (ket (bos false) (bos true))=a•ket (fer i) (bos true):=by
  funext x y
  rcases x with ⟨p,r⟩;rcases y with ⟨q,s⟩
  cases i <;>cases p <;>cases q <;>cases r <;>cases s <;>
    simp [tensorQ,ket,bos,fer,braided,qmap,δ,sg,Pi.smul_apply] <;>ring

theorem q_mixed_right(a b A B U:ℂ)(i:Bool):
    tensorQ a b A B U i false (ket (bos true) (bos false))=(U*A)•ket (bos true) (fer i):=by
  funext x y
  rcases x with ⟨p,r⟩;rcases y with ⟨q,s⟩
  cases i <;>cases p <;>cases q <;>cases r <;>cases s <;>
    simp [tensorQ,ket,bos,fer,braided,qmap,δ,sg,Pi.smul_apply] <;>ring

theorem q_identical_fer(a b A B U:ℂ)(i:Bool):
    tensorQ a b A B U i false (ket (fer i) (bos false))=(-U*A)•ket (fer i) (fer i):=by
  funext x y
  rcases x with ⟨p,r⟩;rcases y with ⟨q,s⟩
  cases i <;>cases p <;>cases q <;>cases r <;>cases s <;>
    simp [tensorQ,ket,bos,fer,braided,qmap,δ,sg,Pi.smul_apply] <;>ring

theorem s_bottom_bos(c d C D U:ℂ)(i:Bool):
    tensorS c d C D U true i (ket (fer i) (bos true))=d•ket (bos true) (bos true):=by
  funext x y
  rcases x with ⟨p,r⟩;rcases y with ⟨q,s⟩
  cases i <;>cases p <;>cases q <;>cases r <;>cases s <;>
    simp [tensorS,ket,bos,fer,braided,smap,δ,sg,Pi.smul_apply] <;>ring

#print axioms q_top
#print axioms s_cross
#print axioms s_bottom_bos
end AdS5CFT4.Perturbative.MagnonRep.Intertwining
