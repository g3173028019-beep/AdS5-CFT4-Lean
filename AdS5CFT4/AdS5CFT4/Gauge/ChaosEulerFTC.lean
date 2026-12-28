import AdS5CFT4.Gauge.ChaosEulerSolve
/-! # Actual radial derivatives and uniqueness at an ordinary/Fuchs pair
Forcing H in the singular row is allowed to be merely continuous. This
is needed after the genuine ultraviolet logarithmic term is subtracted.
The original interval integral both produces and characterizes the
bounded solution: no free singular homogeneous solution is admitted. -/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos.Euler
open Real Complex Set Filter MeasureTheory
open AdS5CFT4.Gauge.BulkSound
open AdS5CFT4.Gauge.ShearVolterra (Seg clip)
open AdS5CFT4.Gauge.VectorShear (zero left)
open scoped Topology
def rawPrim (n:ℕ) (F:S):S:=xM*mean n F
theorem raw_eq (n:ℕ) (F:S) (u:Seg):
    ((u:ℝ):ℂ)^(n+1)*mean n F u=∫t in (0:ℝ)..(u:ℝ),(t:ℂ)^n*extn F t:=by
  let P:=fun t:ℝ=>(t:ℂ)^n*extn F t
  have e (t:ℝ) (ht:t∈uIcc (0:ℝ) 1):
    ((u:ℝ):ℂ)^n*(((clip t:ℝ):ℂ)^n*F (left u (clip t)))=P ((u:ℝ)*t):=by
    rw [uIcc_of_le zero_le_one] at ht
    have k:(left u (clip t):ℝ)=(u:ℝ)*t:=by simp [left,clip,projIcc_of_mem zero_le_one ht]
    unfold P;rw [←k,ext_val,k];simp [clip,projIcc_of_mem zero_le_one ht,mul_pow];ring
  have d:=intervalIntegral.smul_integral_comp_add_mul (a:=0) (b:=1) P (u:ℝ) 0
  simp only [mul_zero,add_zero,mul_one,zero_add,Complex.real_smul] at d
  change ((u:ℝ):ℂ)^(n+1)*(∫t in (0:ℝ)..1,((clip t:ℝ):ℂ)^n*F (left u (clip t)))=_
  rw [pow_succ',mul_assoc,←intervalIntegral.integral_const_mul,intervalIntegral.integral_congr e];exact d
theorem cancels (s:ℝ):W (-s)*W s=1:=by
  ext x;change (Real.exp (-(-s)*(x:ℝ)):ℂ)*(Real.exp (-s*(x:ℝ)):ℂ)=1
  rw [←Complex.ofReal_mul,←Real.exp_add];simp
theorem damp_action (m:ℕ) (σ:ℝ) (F:S):W (-σ)*damp m σ (W σ*F)=mean m F:=by
  change W (-σ)*(W σ*mean m (W (-σ)*(W σ*F)))=mean m F
  simp only [←mul_assoc,cancels,one_mul]
theorem prim_action (m:ℕ) (σ:ℝ) (F:S):W (-σ)*prim m σ (W σ*F)=rawPrim m F:=by
  change W (-σ)*(xM*damp m σ (W σ*F))=_
  rw [mul_left_comm,damp_action];rfl
def load (m:ℕ) (σ:ℝ) (p0:ℂ) (F G H:S):X:=
  ⟨W σ*ContinuousMap.const _ p0+prim 0 σ (W σ*F),
   damp m σ (W σ*H)+prim (m+1) σ (W σ*G)⟩
def P (σ:ℝ) (U:X):S:=W (-σ)*U.1
def Q (σ:ℝ) (U:X):S:=W (-σ)*U.2
set_option maxHeartbeats 450000 in
theorem direct (m:ℕ) (σ:ℝ) (c p0:ℂ) (A B C D F G H:S) {U:X}
 (eq:U-step m σ c A B C D U=load m σ p0 F G H):
    P σ U=ContinuousMap.const _ p0+rawPrim 0 (F+A*P σ U+B*Q σ U) ∧
    Q σ U=mean m (H+c•Q σ U)+rawPrim (m+1) (G+C*P σ U+D*Q σ U):=by
  have p:W σ*P σ U=U.1:=by unfold P;rw [←mul_assoc,mul_comm (W σ),cancels,one_mul]
  have q:W σ*Q σ U=U.2:=by unfold Q;rw [←mul_assoc,mul_comm (W σ),cancels,one_mul]
  have rowa (a b:S):row a b U=W σ*(a*P σ U+b*Q σ U):=by
    change a*U.1+b*U.2=_;rw [←p,←q];ring
  have a:=congrArg Prod.fst (eq_add_of_sub_eq eq)
  have b:=congrArg Prod.snd (eq_add_of_sub_eq eq)
  change U.1=W σ*ContinuousMap.const _ p0+prim 0 σ (W σ*F)+prim 0 σ (row A B U) at a
  change U.2=(damp m σ (W σ*H)+prim (m+1) σ (W σ*G))+(prim (m+1) σ (row C D U)+c•damp m σ U.2) at b
  constructor
  · conv_lhs=>unfold P;rw [a,rowa,mul_add,mul_add,prim_action,prim_action,←mul_assoc,cancels,one_mul]
    simp only [rawPrim,map_add,mul_add];ac_rfl
  · conv_lhs=>unfold Q;rw [b,rowa,←q,mul_add,mul_add,mul_add,damp_action,prim_action,prim_action,mul_smul_comm,damp_action]
    simp only [rawPrim,map_add,map_smul,mul_add];ac_rfl
#print axioms direct
end AdS5CFT4.Gauge.Chaos.Euler
