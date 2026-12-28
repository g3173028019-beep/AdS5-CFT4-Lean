import AdS5CFT4.SUSY.DyonChiral
import AdS4CFT3.RoundThreeFrame
/-! True 4d Lorentzian cylinder spatial spin connection in the
original ten-dimensional MW realization. Three spatial gamma
matrices square to +1, the time gamma squares to −1. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.Cylinder
open Matrix BigOperators Dyon
open AdS4CFT3.OneLoop.Frame
def idx(i:Fin 3):I10:=Sum.inl (![1,2,3] i:Fin 5)
def sp(i:Fin 3):M32:=g10 (idx i)
abbrev T:M32:=g10 (Sum.inl 0)
def vol:M32:=(sp 0*sp 1)*sp 2
def rotorGen:M32:=T*vol
lemma idx_injective:Function.Injective idx:=by
 intro i j H
 fin_cases i <;>fin_cases j <;>simp [idx] at H ⊢
lemma idx_ne_time(i:Fin 3):idx i≠Sum.inl 0:=by fin_cases i <;>decide
lemma sp_sq(i:Fin 3):sp i*sp i=1:=by
 rw [sp,g10_sq]
 simp [sig10,idx_ne_time]
lemma sp_anti(i j:Fin 3)(h:i≠j):sp i*sp j= -(sp j*sp i):=by
 unfold sp
 exact g10_anti (fun E=>h (idx_injective E))
lemma T_sq:T*T= -(1:M32):=by
 change g10 (Sum.inl 0)*g10 (Sum.inl 0)=_
 rw [g10_sq];norm_num [sig10]
lemma T_anti(i:Fin 3):T*sp i= -(sp i*T):=by
 unfold sp
 exact g10_anti (idx_ne_time i).symm
lemma spv0:sp 0*vol=sp 1*sp 2:=by
 unfold vol
 rw [show sp 0*(sp 0*sp 1*sp 2)=(sp 0*sp 0)*sp 1*sp 2 by noncomm_ring,sp_sq,one_mul]
lemma spv1:sp 1*vol= -(sp 0*sp 2):=by
 unfold vol
 rw [←mul_assoc,←mul_assoc,sp_anti 1 0 (by decide),neg_mul,mul_assoc,sp_sq,mul_one,neg_mul]
lemma spv2:sp 2*vol=sp 0*sp 1:=by
 unfold vol
 calc
  _= (sp 2*sp 0)*sp 1*sp 2:=by noncomm_ring
  _= -(sp 0*(sp 2*sp 1)*sp 2):=by rw [sp_anti 2 0 (by decide)];noncomm_ring
  _=(sp 0*sp 1)*(sp 2*sp 2):=by rw [sp_anti 2 1 (by decide)];noncomm_ring
  _=_:=by rw [sp_sq,mul_one]
lemma vol_sq:vol*vol= -(1:M32):=by
 calc
  _=sp 0*sp 1*(sp 2*vol):=by unfold vol;noncomm_ring
  _=sp 0*(sp 1*sp 0)*sp 1:=by rw [spv2];noncomm_ring
  _= -((sp 0*sp 0)*(sp 1*sp 1)):=by rw [sp_anti 1 0 (by decide)];noncomm_ring
  _=_:=by rw [sp_sq,sp_sq,one_mul]
lemma T_vol:T*vol= -(vol*T):=by
 unfold vol
 calc
  _=(T*sp 0)*sp 1*sp 2:=by noncomm_ring
  _= -(sp 0*(T*sp 1)*sp 2):=by rw [T_anti];noncomm_ring
  _=sp 0*sp 1*(T*sp 2):=by rw [T_anti];noncomm_ring
  _=_:=by rw [T_anti];noncomm_ring
lemma rotor_square:rotorGen*rotorGen= -(1:M32):=by
 unfold rotorGen
 calc
  _=T*(vol*T)*vol:=by noncomm_ring
  _= -((T*T)*(vol*vol)):=by rw [show vol*T= -(T*vol) by rw [T_vol,neg_neg]];noncomm_ring
  _=_:=by rw [T_sq,vol_sq,neg_mul,mul_neg,neg_neg,one_mul]
def connectionCore(i:Fin 3):M32:=∑j:Fin 3,∑k:Fin 3,(eps i k j:ℂ) • (sp j*sp k)
theorem connection_core(i:Fin 3):connectionCore i=(-2:ℂ) • (sp i*vol):=by
 fin_cases i
 · change connectionCore 0=(-2:ℂ) • (sp 0*vol)
   rw [spv0]
   simp [connectionCore,Fin.sum_univ_three,eps,sp_anti 2 1 (by decide)]
   module
 · change connectionCore 1=(-2:ℂ) • (sp 1*vol)
   rw [spv1]
   simp [connectionCore,Fin.sum_univ_three,eps,sp_anti 2 0 (by decide)]
   module
 · change connectionCore 2=(-2:ℂ) • (sp 2*vol)
   rw [spv2]
   simp [connectionCore,Fin.sum_univ_three,eps,sp_anti 1 0 (by decide)]
   module
/-- The input sign is +1 for actual left-invariant, −1 for
actual right-invariant frame with equal orientation at q=1. -/
def spinConnection(R s:ℝ)(i:Fin 3):M32:=((s/(4*R):ℝ):ℂ) • connectionCore i
theorem actual_spin_connection(R s:ℝ)(h:R≠0)(i:Fin 3):
 spinConnection R s i=(((-s)/(2*R):ℝ):ℂ) • (sp i*vol):=by
 rw [spinConnection,connection_core,smul_smul]
 congr 1
 exact_mod_cast (show s/(4*R)*(-2)= -s/(2*R) by field_simp [h];ring)
#print axioms vol_sq
#print axioms rotor_square
#print axioms actual_spin_connection
end AdS5CFT4.SUSY.IIBSpin.Cylinder
