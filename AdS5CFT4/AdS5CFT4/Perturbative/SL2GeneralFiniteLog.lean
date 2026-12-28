import AdS5CFT4.Perturbative.BESWeakJointCharge
import AdS5CFT4.Perturbative.SL2FiniteGPhaseCorrection
import AdS5CFT4.Perturbative.SL2GeneralBetheCyclicity

/-! Actual complete physical SL(2) asymptotic logarithmic equation in
a smooth real momentum coordinate, valid also near p=π. The variable
t is the *bare* rapidity; physical rapidity is radical-dressed.
Reciprocal scattering is the h/h_rev source of BKV arXiv:1505.06745
(as in SL2FiniteGPhaseCorrection). Both true all-charge BES phase and
the exterior Z ratio are retained. Wrapping is not included. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.Finite
open Real Complex Finset BES MagnonRep BetheFiniteG
open scoped Topology ComplexConjugate

def momentum(t:ℝ):ℝ:=π-2*Real.arctan (2*t)
def physicalU(g t:ℝ):ℝ:=energy g (momentum t)*t

theorem momentum_physical(t:ℝ):0<momentum t ∧ momentum t<2*π:=by
  unfold momentum
  constructor <;> linarith [Real.arctan_lt_pi_div_two (2*t),Real.neg_pi_div_two_lt_arctan (2*t)]

theorem halfTrig(t:ℝ):
    Real.cos (momentum t/2)=Real.sin (Real.arctan (2*t)) ∧
    Real.sin (momentum t/2)=Real.cos (Real.arctan (2*t)):=by
  have E:momentum t/2=π/2-Real.arctan (2*t):=by unfold momentum;ring
  rw [E,Real.cos_pi_div_two_sub,Real.sin_pi_div_two_sub]
  exact ⟨rfl,rfl⟩

theorem actualU(g t:ℝ):rapidity g (momentum t)=physicalU g t:=by
  unfold rapidity physicalU
  rw [(halfTrig t).1,(halfTrig t).2]
  have A:Real.cos (Real.arctan (2*t))≠0:=(Real.cos_arctan_pos _).ne'
  have B:Real.sin (Real.arctan (2*t))/Real.cos (Real.arctan (2*t))=2*t:=by
    rw [←Real.tan_eq_sin_div_cos,Real.tan_arctan]
  rw [show Real.sin (Real.arctan (2*t))=2*t*Real.cos (Real.arctan (2*t)) from (div_eq_iff A).mp B]
  field_simp [A] <;>ring

def scatterLog(g t s:ℝ):ℝ:=Real.arctan (physicalU g t-physicalU g s)+
    BES.theta g (momentum t) (momentum s)-extra g (momentum t,momentum s)/2
def logMap {n:ℕ}(L:ℕ)(z:ℝ×(Fin n→ℝ)):Fin n→ℝ:=
  fun i=>(L:ℝ)*Real.arctan (2*z.2 i)+∑j,scatterLog z.1 (z.2 i) (z.2 j)

theorem physicalU_zero(t:ℝ):physicalU 0 t=t:=by simp [physicalU,energy]
theorem theta_zero_all(p q:ℝ):BES.theta 0 p q=0:=by
  unfold BES.theta
  have A(k:ℕ×ℕ):allTerm 0 p q k=0:=by
    unfold allTerm
    split
    · have H:=allCoefficient_bound 0 k.1 k.2
      simp at H
      simp [H]
    · rfl
  simp_rw [A,tsum_zero]

theorem logMap_zero {n L:ℕ}(r:Fin n→ℝ):
    logMap L (0,r)=fun i=>General.phase L r (r i):=by
  funext i
  unfold logMap scatterLog General.phase
  simp [physicalU_zero,theta_zero_all,extra,Wr,Wi,amplitude]

theorem extra_exchange(g p q:ℝ):extra g (q,p)= -extra g (p,q):=by
  unfold extra Wr Wi
  dsimp only
  rw [show (q-p)/2= -((p-q)/2) by ring,Real.cos_neg,Real.sin_neg]
  have E:-(amplitude g q*amplitude g p* -Real.sin ((p-q)/2))/
      (1-amplitude g q*amplitude g p*Real.cos ((p-q)/2))=
      -(-(amplitude g p*amplitude g q*Real.sin ((p-q)/2))/
      (1-amplitude g p*amplitude g q*Real.cos ((p-q)/2))):=by ring
  rw [E,Real.arctan_neg];ring

theorem scatterLog_exchange(g t s:ℝ):scatterLog g s t= -scatterLog g t s:=by
  unfold scatterLog
  rw [show physicalU g s-physicalU g t= -(physicalU g t-physicalU g s) by ring,
    Real.arctan_neg,theta_exchange,extra_exchange]
  ring

theorem scatterLog_diagonal(g t:ℝ):scatterLog g t t=0:=by linarith [scatterLog_exchange g t t]

theorem log_sum {n L:ℕ}(g:ℝ)(r:Fin n→ℝ):
    ∑i,logMap L (g,r) i=(L:ℝ)*(∑i,Real.arctan (2*r i)):=by
  have H:(∑i:Fin n,∑j,scatterLog g (r i) (r j))=
     -(∑i:Fin n,∑j,scatterLog g (r i) (r j)):=by
    calc
      _=∑i:Fin n,∑j,scatterLog g (r j) (r i):=sum_comm
      _=_:=by
        rw [←sum_neg_distrib]
        refine sum_congr rfl fun i _=>?_
        rw [←sum_neg_distrib]
        exact sum_congr rfl fun j _=>scatterLog_exchange g (r i) (r j)
  have Z:(∑i:Fin n,∑j,scatterLog g (r i) (r j))=0:=by linarith
  unfold logMap
  simp only [sum_add_distrib,←mul_sum,Z,add_zero]

#print axioms actualU
#print axioms logMap_zero
#print axioms log_sum
end AdS5CFT4.Perturbative.SL2.Finite
