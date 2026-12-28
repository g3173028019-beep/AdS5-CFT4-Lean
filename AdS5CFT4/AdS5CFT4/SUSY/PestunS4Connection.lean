import AdS5CFT4.SUSY.PestunS4Geometry
import AdS5CFT4.SUSY.DInstantonEuclideanSlash

/-! Actual orthonormal coframe on the round S4 stereographic
patch and its torsion-free SO(4) connection. Lift this connection
to the genuine Euclidean Clifford matrices, not an assumed
differential equation for the supersymmetry parameter. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.PestunS4
open IIBSpin EuInstanton

def coframe(r:ℝ)(x:X4)(μ a:Fin 4):ℝ:=if μ=a then omega r x else 0
def dFrame(r:ℝ)(x:X4)(ν μ a:Fin 4):ℝ:=if μ=a then dOmega r x ν else 0
def omegaFrame(r:ℝ)(x:X4)(μ a b:Fin 4):ℝ:=
 (if μ=a then logJet r x b else 0)-(if μ=b then logJet r x a else 0)

lemma coframe_deriv(r:ℝ)(x:X4)(ν μ a:Fin 4):
 HasDerivAt (fun t=>coframe r (path x ν t) μ a) (dFrame r x ν μ a) 0:=by
 by_cases E:μ=a
 · simpa [coframe,dFrame,E] using omega_deriv r x ν
 · simpa [coframe,dFrame,E] using hasDerivAt_const (0:ℝ) (0:ℝ)

theorem coframe_metric(r:ℝ)(x:X4)(μ ν:Fin 4):
 ∑a:Fin 4,coframe r x μ a*coframe r x ν a=omega r x^2*(if μ=ν then 1 else 0):=by
 classical
 by_cases E:μ=ν
 · subst ν
   simp [coframe,ite_mul,pow_two,eq_comm]
 · simp [coframe,ite_mul,E,Ne.symm E,eq_comm]
theorem spin_connection_skew(r:ℝ)(x:X4)(μ a b:Fin 4):
 omegaFrame r x μ a b= -omegaFrame r x μ b a:=by unfold omegaFrame;ring
lemma dOmega_eq(r:ℝ)(x:X4)(μ:Fin 4):
 dOmega r x μ=omega r x*logJet r x μ:=by unfold dOmega logJet;ring

lemma frame_contract(r:ℝ)(x:X4)(μ ν a:Fin 4):
 ∑b:Fin 4,omegaFrame r x μ a b*coframe r x ν b=
 omega r x*omegaFrame r x μ a ν:=by
 classical
 simp [coframe,mul_ite,mul_comm]

theorem actual_torsion_free(r:ℝ)(x:X4)(μ ν a:Fin 4):
 dFrame r x μ ν a-dFrame r x ν μ a+
 (∑b:Fin 4,omegaFrame r x μ a b*coframe r x ν b)-
 (∑b:Fin 4,omegaFrame r x ν a b*coframe r x μ b)=0:=by
 rw [frame_contract,frame_contract]
 unfold dFrame omegaFrame
 simp only [dOmega_eq,mul_sub]
 by_cases D:μ=ν
 · subst ν;ring
 · by_cases A:μ=a
   · subst a;simp [D,Ne.symm D]
   · by_cases B:ν=a
     · subst a;simp [D,Ne.symm D]
     · simp [A,B,Ne.symm A,Ne.symm B,D,Ne.symm D]

def gam(i:Fin 4):M32:=EΓ (Sum.inl i.castSucc)
theorem gam_cliff(i j:Fin 4):gam i*gam j+gam j*gam i=if i=j then (2:ℂ) • (1:M32) else 0:=by
 unfold gam
 rw [EΓ_cliff]
 simp
def xslash(x:X4):M32:=∑i:Fin 4,(x i:ℂ) • gam i
def pad(x:X4):I10→ℝ:=Sum.elim (Fin.lastCases 0 x) (fun _=>0)
lemma xslash_full(x:X4):xslash x=EuInstanton.slash (pad x):=by
 unfold xslash EuInstanton.slash
 rw [Fintype.sum_sum_type]
 simp only [pad,Sum.elim_inl,Sum.elim_inr,Complex.ofReal_zero,zero_smul,Finset.sum_const_zero,add_zero]
 conv_rhs=>rw [Fin.sum_univ_castSucc]
 simp only [gam,Fin.lastCases_castSucc,Fin.lastCases_last,Complex.ofReal_zero,zero_smul,add_zero]
theorem xslash_sq(x:X4):xslash x*xslash x=(sqNorm x:ℂ) • (1:M32):=by
 rw [xslash_full,slash_square]
 have H:EuInstanton.euNorm (pad x)=sqNorm x:=by
  unfold EuInstanton.euNorm pad sqNorm
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,zero_pow (by decide:2≠0),Finset.sum_const_zero,add_zero]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_castSucc,Fin.lastCases_last,zero_pow (by decide:2≠0),add_zero]
 rw [H]
lemma gam_xslash_anti(i:Fin 4)(x:X4):
 gam i*xslash x+xslash x*gam i=(2*(x i:ℂ)) • (1:M32):=by
 unfold xslash
 simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,←Finset.sum_add_distrib,←smul_add,gam_cliff,smul_ite,smul_zero,smul_smul]
 simp [mul_comm]

def spinConn(r:ℝ)(x:X4)(μ:Fin 4):M32:=
 (1/4:ℂ) • ∑a:Fin 4,∑b:Fin 4,(omegaFrame r x μ a b:ℂ) • (gam a*gam b)

lemma conn_sum(r:ℝ)(x:X4)(μ:Fin 4):
 spinConn r x μ=(1/4:ℂ) •
 (gam μ*xslash (logJet r x)-xslash (logJet r x)*gam μ):=by
 unfold spinConn omegaFrame xslash
 simp only [Complex.ofReal_sub,apply_ite Complex.ofReal,Complex.ofReal_zero,sub_smul,ite_smul,zero_smul,Finset.sum_sub_distrib,
    Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]
 have H:(∑a:Fin 4,∑b:Fin 4,if μ=a then (logJet r x b:ℂ) • (gam a*gam b) else 0)=
    ∑b:Fin 4,(logJet r x b:ℂ) • (gam μ*gam b):=by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb;simp
 rw [H]
 simp

lemma slash_log(r:ℝ)(x:X4):
 xslash (logJet r x)=(-((omega r x:ℂ)/(2*r^2))) • xslash x:=by
 unfold xslash logJet
 push_cast
 rw [Finset.smul_sum]
 apply Finset.sum_congr rfl
 intro j hj
 rw [smul_smul]
 apply congrArg (fun z:ℂ=>z • gam j)
 ring

theorem actual_spin_connection(r:ℝ)(x:X4)(μ:Fin 4):
 spinConn r x μ= -((omega r x:ℂ)/(4*r^2)) • (gam μ*xslash x-(x μ:ℂ) • (1:M32)):=by
 rw [conn_sum,slash_log,mul_smul_comm,smul_mul_assoc,←smul_sub,smul_smul]
 have H:=gam_xslash_anti μ x
 -- rewrite reverse product through exact anticommutator
 rw [show xslash x*gam μ=(2*(x μ:ℂ)) • (1:M32)-gam μ*xslash x by
  exact eq_sub_of_add_eq ((add_comm _ _).trans H)] 
 simp only [smul_sub,smul_smul]
 module

#print axioms actual_torsion_free
#print axioms xslash_sq
#print axioms actual_spin_connection
end AdS5CFT4.SUSY.PestunS4
