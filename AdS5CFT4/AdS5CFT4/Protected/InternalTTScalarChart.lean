import AdS5CFT4.Protected.InternalTTScalarNormalization
/-! Connect the measured global angular tensor to the literal
stereographic-chart harmonic used in the original Einstein equation.
Group the real nonprojection coordinates into the two complex
planes A and B, with the remaining real coordinate and projection
coordinate in the third plane. The global field is the very
same pullback covector, not an independently normalized seed. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.InternalTT.Cubic
open Complex Real
open AdS5CFT4.Protected.KK.ThreeForm
open AdS5CFT4.Moduli.IIB.RR
open InternalTwo

def cart(y:Chart):Chart6:=![(stereo y).2 0,(stereo y).2 1,(stereo y).2 2,(stereo y).2 3,(stereo y).2 4,(stereo y).1]
def velocity(y:Chart)(i:Idx):Chart6:=
 ![(sVel y (coordE i)).2 0,(sVel y (coordE i)).2 1,
   (sVel y (coordE i)).2 2,(sVel y (coordE i)).2 3,(sVel y (coordE i)).2 4,
   (sVel y (coordE i)).1]

lemma actual_unit_cart(y:Chart):q6 (cart y)=1:=by
 have E:=stereo_unit y
 unfold ep δdot at E
 unfold q6 cart
 norm_num [Fin.sum_univ_succ] at E ⊢
 linarith

def complexCart(y:Chart):RoundFive.T:=WithLp.toLp 2
 ![(cart y 0:ℂ)+I*cart y 1,(cart y 2:ℂ)+I*cart y 3,(cart y 4:ℂ)+I*cart y 5]

theorem actual_complex_cart_norm(y:Chart):‖complexCart y‖^2=1:=by
 rw [PiLp.norm_sq_eq_of_L2 (fun _:Fin 3=>ℂ)]
 have E:=actual_unit_cart y
 unfold q6 at E
 unfold complexCart
 norm_num [Fin.sum_univ_three,Fin.sum_univ_succ,Complex.sq_norm,normSq_apply] at E ⊢
 linarith

def globalPoint(y:Chart):RoundFive.S:=⟨complexCart y,mem_sphere_zero_iff_norm.mpr (by
 have h:=actual_complex_cart_norm y
 nlinarith [norm_nonneg (complexCart y)])⟩

theorem actual_global_cart(y:Chart):sphereCart (globalPoint y)=cart y:=by
 funext i
 unfold sphereCart RoundFive.real6 globalPoint complexCart
 fin_cases i <;>norm_num

def ambientPull(y:Chart)(i:Idx):ℂ:=∑j:Axis,V (sphereCart (globalPoint y)) j*(velocity y i j:ℂ)

theorem actual_tensor_seed_pullback(y:Chart)(i:Idx):ambientPull y i=omega i y:=by
 rw [←actual_pullback]
 unfold ambientPull
 rw [actual_global_cart]
 unfold V
 rw [a_read,b_read]
 unfold cart velocity originalCov numA numB
 norm_num [a6,b6,Fin.sum_univ_succ]
 ring

theorem actual_tensor_global_pullback(y:Chart)(i j:Idx):
 ambientPull y i*ambientPull y j=tensor i j y:=by
 rw [actual_tensor_seed_pullback,actual_tensor_seed_pullback];rfl

#print axioms actual_global_cart
#print axioms actual_tensor_seed_pullback
#print axioms actual_tensor_global_pullback
end AdS5CFT4.Protected.KK.InternalTT.Cubic
