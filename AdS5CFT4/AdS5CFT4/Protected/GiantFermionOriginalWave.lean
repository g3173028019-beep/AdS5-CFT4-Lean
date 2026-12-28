import AdS5CFT4.Protected.GiantFermionNormalFrame
import AdS5CFT4.Protected.GiantFermionSphereDirac
import AdS5CFT4.Protected.GiantWorldvolumeModeEquation

/-! The maximal giant fermionic frequency follows from the actual
projected original Lorentzian quadratic D3 action (as a physical
input), rather than from a preassigned harmonic eigenvalue.
Selected complexified Weyl modes; the real MW equation is the real
form of the same linear operator. Do not infer the complete quantum
partition function or full multiplicities from these seed solutions. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantFermion
open AdS5CFT4.SUSY.IIBSpin AdS5CFT4.SUSY.SchurKK
open AdS4CFT3.OneLoop.Frame
open AdS5CFT4.Protected.GiantFluct (timeWave timeWave_deriv E_scale)
open Matrix Finset Complex
open scoped Quaternion

def sLeg(i:Fin 3):M32:=S (Fin.castLE (by decide:3≤5) i)

lemma alpha_products(i j:Fin 3):alpha i*alpha j=sLeg i*sLeg j:=by
 unfold alpha sLeg
 calc _=T*(S (Fin.castLE (by decide:3≤5) i)*T)*S (Fin.castLE (by decide:3≤5) j):=by noncomm_ring
      _= -(T*T)*S (Fin.castLE (by decide:3≤5) i)*S (Fin.castLE (by decide:3≤5) j):=by
        rw [show S (Fin.castLE (by decide:3≤5) i)*T= -(T*S (Fin.castLE (by decide:3≤5) i)) by rw [T_S_anti,neg_neg]]
        noncomm_ring
      _=_:=by rw [T_sq,neg_neg,one_mul]

def intrinsic10(i:Fin 3):M32:=(1/4:ℂ) • ∑j:Fin 3,∑k:Fin 3,(intrinsicOmega i j k:ℂ) • (sLeg j*sLeg k)

theorem measured_spin_lift(i:Fin 3)(b:Bool)(w:W2):
 intrinsic10 i *ᵥ embed b w=embed b (intrinsicSpin i *ᵥ w):=by
 have E(j k:Fin 3):(sLeg j*sLeg k) *ᵥ embed b w=embed b ((sig j*sig k) *ᵥ w):=by
  rw [←alpha_products,←Matrix.mulVec_mulVec,original_alpha_action,original_alpha_action,Matrix.mulVec_mulVec]
 unfold intrinsic10 intrinsicSpin
 simp only [Matrix.smul_mulVec,Matrix.sum_mulVec]
 simp_rw [E,←embed_smul]
 simp only [Fin.sum_univ_three,←embed_add,←embed_smul]

/-- Actual covariant tangent first jets (including true sphere spin
connection) and projected original RR equation. The supplied normal
frame is a function of global time, not an extra physical field. -/
def rawWorld(qnormal:Fin 4→ℝ)(t:ℝ)(v dv:V32)(ds:Fin 3→V32):V32:=
 (unprojected (T *ᵥ dv+
   (∑i:Fin 3,sLeg i *ᵥ (ds i+intrinsic10 i *ᵥ v))+
   (T*normalSpinConnection qnormal t) *ᵥ v,contractedRR 4 *ᵥ v)).1

def pauliWorld(b:Bool)(w dt:W2)(ds:Fin 3→W2):W2:=
 Complex.I • dt+Complex.I • (∑i:Fin 3,sig i *ᵥ (ds i+intrinsicSpin i *ᵥ w))+(sgn b/2) • w

theorem measured_Weyl_world(qnormal:Fin 4→ℝ)(t:ℝ)(b:Bool)(w dt:W2)(ds:Fin 3→W2):
 Complex.I • ((-T) *ᵥ rawWorld qnormal t (embed b w) (embed b dt) (fun i=>embed b (ds i)))=
 embed b (pauliWorld b w dt ds):=by
 unfold rawWorld
 rw [corotating_RR_normal qnormal t _ (embed_chiral _ _)]
 have Htime(v:V32):(-T) *ᵥ (T *ᵥ v)=v:=by
  rw [Matrix.mulVec_mulVec,neg_mul,T_sq,neg_neg,Matrix.one_mulVec]
 have Hnormal(v:V32):(-T) *ᵥ ((T*normalB) *ᵥ v)=normalB *ᵥ v:=by
  rw [Matrix.mulVec_mulVec,show (-T)*(T*normalB)=normalB by rw [←mul_assoc,neg_mul,T_sq,neg_neg,one_mul]]
 rw [Matrix.mulVec_add,Matrix.mulVec_add,Htime,Matrix.mulVec_smul,Hnormal,Matrix.mulVec_sum,original_normal_action]
 have E(i:Fin 3):(-T) *ᵥ (sLeg i *ᵥ (embed b (ds i)+intrinsic10 i *ᵥ embed b w))=
   embed b (sig i *ᵥ (ds i+intrinsicSpin i *ᵥ w)):=by
  rw [measured_spin_lift,←embed_add,Matrix.mulVec_mulVec,show (-T)*sLeg i=alpha i by rfl,original_alpha_action]
 simp_rw [E]
 simp only [pauliWorld,embed_add,embed_smul,Fin.sum_univ_three,smul_add,smul_smul]
 have K:Complex.I*((1/2)*(-Complex.I*sgn b))=sgn b/2:=by
  calc _= -(Complex.I*Complex.I)*sgn b/2:=by ring
       _=_:=by rw [Complex.I_mul_I,neg_neg,one_mul]
 rw [K]

def selectedFrequency(b:Bool)(n:ℕ):ℝ:=n+3/2+(if b then 1 else -1)/2
def selectedWave(b:Bool)(n:ℕ)(t:ℝ)(q:H):W2:=timeWave (selectedFrequency b n) t • spinSeed n q

lemma measured_time(b:Bool)(n:ℕ)(t:ℝ)(q:H)(a:Fin 2):
 HasDerivAt (fun x=>selectedWave b n x q a)
   ((Complex.I*(selectedFrequency b n:ℂ))*selectedWave b n t q a) t:=by
 have H:=(timeWave_deriv (selectedFrequency b n) t).mul_const (spinSeed n q a)
 convert H using 1 <;>simp [selectedWave,mul_assoc]

lemma measured_space(b:Bool)(n:ℕ)(t:ℝ)(q:H)(i:Fin 3)(a:Fin 2):
 E i (fun x=>selectedWave b n t x a) q=
 timeWave (selectedFrequency b n) t*E i (fun x=>spinSeed n x a) q:=
 E_scale _ _ (seed_differentiable n a q)

theorem measured_frequency(b:Bool)(n:ℕ)(t:ℝ)(q:H):
 pauliWorld b (selectedWave b n t q)
   (fun a=>deriv (fun x=>selectedWave b n x q a) t)
   (fun i a=>E i (fun x=>selectedWave b n t x a) q)=0:=by
 have J:(fun a=>deriv (fun x=>selectedWave b n x q a) t)=
   (Complex.I*(selectedFrequency b n:ℂ)) • selectedWave b n t q:=by
  ext a;exact (measured_time b n t q a).deriv
 have K(i:Fin 3):(fun a=>E i (fun x=>selectedWave b n t x a) q)=
  timeWave (selectedFrequency b n) t • (fun a=>E i (fun x=>spinSeed n x a) q):=by ext a;exact measured_space b n t q i a
 rw [pauliWorld,J]
 have H(i:Fin 3):sig i *ᵥ ((fun a=>E i (fun x=>selectedWave b n t x a) q)+intrinsicSpin i *ᵥ selectedWave b n t q)=
    timeWave (selectedFrequency b n) t • (sig i *ᵥ ((fun a=>E i (fun x=>spinSeed n x a) q)+intrinsicSpin i *ᵥ spinSeed n q)):=by
  rw [K,selectedWave,Matrix.mulVec_smul,←smul_add,Matrix.mulVec_smul]
 simp_rw [H,←Finset.smul_sum]
 rw [smul_comm Complex.I (timeWave (selectedFrequency b n) t)]
 change _+timeWave (selectedFrequency b n) t • spatialDirac (spinSeed n) q+_=_
 rw [positive_dirac_seed,selectedWave]
 simp only [smul_smul]
 have W:(selectedFrequency b n:ℂ)=(n:ℂ)+3/2+sgn b/2:=by
  cases b <;>norm_num [selectedFrequency,sgn]
 rw [W]
 simp only [←mul_assoc,Complex.I_mul_I,neg_one_mul]
 module

theorem frequencies(n:ℕ):selectedFrequency false n=n+1 ∧ selectedFrequency true n=n+2:=by
 norm_num [selectedFrequency];constructor <;>ring

#print axioms measured_spin_lift
#print axioms measured_Weyl_world
#print axioms measured_frequency
#print axioms frequencies
end AdS5CFT4.Protected.GiantFermion
