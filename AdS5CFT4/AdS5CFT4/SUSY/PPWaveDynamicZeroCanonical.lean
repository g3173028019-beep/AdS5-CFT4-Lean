import AdS5CFT4.SUSY.PPWaveDynamicOscillatorAlgebra
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! Canonical physical free GS zero mode. Parameter t>0
so the worldsheet mass m=t². Before multiplying the common
light-cone normalization, a real dynamical current component
after the actual orthogonal row rotation is p θ1−m x θ2.
Its literal Weyl/Clifford realization is i√m(a†f−f†a).
The physical boson and RR fermion zero-point constants cancel. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.PPWaveDynamical
open CompactMixed
set_option backward.isDefEq.respectTransparency false
def r2:ℂ:=((Real.sqrt 2:ℝ):ℂ)
lemma r2_ne:r2≠0:=by unfold r2;exact_mod_cast (Real.sqrt_pos.2 (show (0:ℝ)<2 by norm_num)).ne'
lemma r2_sq:r2*r2=2:=by unfold r2;exact_mod_cast Real.mul_self_sqrt (show (0:ℝ)≤2 by norm_num)
def Xop{N:ℕ}(t:ℝ)(p:Color N):Op N:=(1/(r2*(t:ℂ))) • (BC p+BA p)
def Pop{N:ℕ}(t:ℝ)(p:Color N):Op N:=(Complex.I*(t:ℂ)/r2) • (BC p-BA p)
def θ1{N:ℕ}(p:Color N):Op N:=(1/r2) • (FC p+FA p)
def θ2{N:ℕ}(p:Color N):Op N:=(Complex.I/r2) • (FC p-FA p)
def qDensity{N:ℕ}(t:ℝ)(p:Color N):Op N:=Pop t p*θ1 p-((t:ℂ)^2) • (Xop t p*θ2 p)
lemma qDensity_actual{N:ℕ}{t:ℝ}(ht:0<t)(p:Color N):
 qDensity t p=(Complex.I*(t:ℂ)) • (sTerm p-tTerm p):=by
 apply LinearMap.ext;intro v
 unfold qDensity Xop Pop θ1 θ2 sTerm tTerm
 simp only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,Module.End.mul_apply,
   map_add,map_sub,map_smul,smul_smul]
 have M:=LinearMap.congr_fun (cross_BAFC p p) v
 change BA p (FC p v)=FC p (BA p v) at M
 rw [M]
 have E:(t:ℂ)≠0:=by exact_mod_cast ht.ne'
 match_scalars <;>field_simp [E,r2_ne] <;>ring_nf <;>
  simp [r2_sq,show r2^2=2 by rw [pow_two,r2_sq]] <;>ring
def physicalEnergy{N:ℕ}(t:ℝ)(p:Color N):Op N:=
 (1/2:ℂ) • (Pop t p*Pop t p+((t:ℂ)^4) • (Xop t p*Xop t p))+
 (Complex.I*(t:ℂ)^2) • (θ1 p*θ2 p)
lemma fC_sq{N:ℕ}(p:Color N):FC p*FC p=0:=by
 have E:=FC_anti p p
 rw [←two_smul ℂ] at E
 apply smul_right_injective (Op N) (by norm_num:(2:ℂ)≠0)
 simpa using E
lemma fA_sq{N:ℕ}(p:Color N):FA p*FA p=0:=by
 have E:=FA_anti p p
 rw [anti,←two_smul ℂ] at E
 apply smul_right_injective (Op N) (by norm_num:(2:ℂ)≠0)
 simpa using E
lemma energy_before_CAR{N:ℕ}{t:ℝ}(ht:0<t)(p:Color N):
 physicalEnergy t p=((t:ℂ)^2/2) •
 (BC p*BA p+BA p*BC p+FC p*FA p-FA p*FC p):=by
 apply LinearMap.ext;intro v
 have C0:=LinearMap.congr_fun (fC_sq p) v
 have A0:=LinearMap.congr_fun (fA_sq p) v
 change FC p (FC p v)=0 at C0
 change FA p (FA p v)=0 at A0
 unfold physicalEnergy Pop Xop θ1 θ2
 simp only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,Module.End.mul_apply,
   map_add,map_sub,map_smul,smul_smul,C0,A0,sub_zero,zero_sub]
 have E:(t:ℂ)≠0:=by exact_mod_cast ht.ne'
 match_scalars <;>field_simp [E,r2_ne] <;>ring_nf <;>
  simp [Complex.I_sq,r2_sq,show r2^2=2 by rw [pow_two,r2_sq]] <;>ring
theorem actual_zero_energy{N:ℕ}{t:ℝ}(ht:0<t)(p:Color N):
 physicalEnergy t p=((t:ℂ)^2) • occTerm p:=by
 rw [energy_before_CAR ht]
 apply LinearMap.ext;intro v
 have C0:=actual_CCR p p
 rw [if_pos rfl] at C0
 have C:=LinearMap.congr_fun C0 v
 change BA p (BC p v)-BC p (BA p v)=v at C
 have A:BA p (BC p v)=BC p (BA p v)+v:=by
   simpa [add_comm] using eq_add_of_sub_eq C
 have F0:=FAFC_anti p p
 simp [δ] at F0
 have F:=LinearMap.congr_fun F0 v
 change FA p (FC p v)+FC p (FA p v)=v at F
 have J:FA p (FC p v)=v-FC p (FA p v):=eq_sub_of_add_eq F
 simp only [occTerm,LinearMap.add_apply,LinearMap.sub_apply,Module.End.mul_apply,LinearMap.smul_apply,A,J]
 module
#print axioms qDensity_actual
#print axioms actual_zero_energy
end AdS5CFT4.SUSY.PPWaveDynamical
