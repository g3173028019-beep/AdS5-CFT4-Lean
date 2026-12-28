import AdS5CFT4.SUSY.PestunAuxWave
import AdS5CFT4.SUSY.PestunS4Twistor
/-! Real chiral version of the already measured
stereographic twistor geometry, now in the literal
Pestun octonionic frame of the localizing auxiliary
spinor. Reuse the actual metric weight derivatives and
general spin connection frame; verify the real Weyl
pair and actual covariant derivative without imposing
the CKS equation as a numerical constraint. -/
noncomputable section
open Matrix BigOperators Finset
namespace AdS5CFT4.SUSY.PestunLocal
open AdS5CFT4.SUSY.PestunS4 (X4 sqNorm path rootOmega omega logJet omegaFrame)

def raw(x:X4)(s c:V):V:=s+slash x *ᵥ c
def realWave(r:ℝ)(x:X4)(s c:V):V:=rootOmega r x • raw x s c
def realTilde(r:ℝ)(x:X4)(s c:V):V:=rootOmega r x • (c-(1/(4*r^2):ℝ) • (slash x *ᵥ s))
def jet(r:ℝ)(x:X4)(s c:V)(μ:Fin 4):V:=
 (logJet r x μ*rootOmega r x/2) • raw x s c+rootOmega r x • (gam (world μ) *ᵥ c)
def conn(r:ℝ)(x:X4)(μ:Fin 4):M:=
 (1/4:ℝ) • ∑a:Fin 4,∑b:Fin 4,(omegaFrame r x μ a b) • (gam (world a)*gam (world b))
lemma slash_path(x:X4)(μ:Fin 4)(t:ℝ):
 slash (path x μ t)=slash x+t • gam (world μ):=by
 simp [slash,path,add_smul,sum_add_distrib,ite_smul,eq_comm]
lemma raw_path(x:X4)(s c:V)(μ:Fin 4)(t:ℝ):
 raw (path x μ t) s c=raw x s c+t • (gam (world μ) *ᵥ c):=by
 rw [raw,slash_path,Matrix.add_mulVec,Matrix.smul_mulVec,raw,add_assoc]
lemma raw_deriv(x:X4)(s c:V)(μ:Fin 4):
 HasDerivAt (fun t=>raw (path x μ t) s c) (gam (world μ) *ᵥ c) 0:=by
 have H:=((hasDerivAt_id' (0:ℝ)).smul_const (gam (world μ) *ᵥ c)).const_add (raw x s c)
 simp_rw [raw_path]
 simpa using H
theorem actual_real_jet(r:ℝ)(x:X4)(s c:V)(μ:Fin 4):
 HasDerivAt (fun t=>realWave r (path x μ t) s c) (jet r x s c μ) 0:=by
 have H:=PestunS4.generic_wave_deriv (fun t=>rootOmega r (path x μ t))
  (fun t=>raw (path x μ t) s c) _ _ (PestunS4.root_deriv r x μ) (raw_deriv x s c μ)
 rw [PestunS4.path_zero] at H
 exact H
lemma conn_raw(r:ℝ)(x:X4)(μ:Fin 4):
 conn r x μ=(1/4:ℝ) •
 (gam (world μ)*slash (logJet r x)-slash (logJet r x)*gam (world μ)):=by
 unfold conn omegaFrame slash
 simp only [sub_smul,ite_smul,zero_smul,sum_sub_distrib]
 -- actual finite frame contraction.
 simp [mul_sum,sum_mul,mul_smul_comm,smul_mul_assoc,eq_comm]
lemma slash_log(r:ℝ)(x:X4):
 slash (logJet r x)=-(omega r x/(2*r^2):ℝ) • slash x:=by
 unfold slash logJet
 rw [smul_sum]
 apply sum_congr rfl;intro i _
 rw [smul_smul]
 apply congrArg (fun z:ℝ=>z • gam (world i));ring
lemma actual_real_conn(r:ℝ)(x:X4)(μ:Fin 4):
 conn r x μ= -(omega r x/(4*r^2):ℝ) •
 (gam (world μ)*slash x-(x μ) • (1:M)):=by
 rw [conn_raw,slash_log,mul_smul_comm,smul_mul_assoc,←smul_sub,smul_smul]
 have E:=actual_slash_anti x (world μ)
 simp [component,world] at E
 have F:slash x*gam (world μ)=(2*x μ) • (1:M)-gam (world μ)*slash x:=
  eq_sub_of_add_eq ((add_comm _ _).trans E)
 rw [F]
 module
-- Same generic Clifford cancellation as PestunS4Twistor,
-- specialized to real spinors; avoids unfolding the concrete 16x16 matrices.
section Algebra
variable {I:Type*}[Fintype I][DecidableEq I]
lemma real_twistor_alg(G X:Matrix I I ℝ)(s c:I→ℝ)(o w a p n:ℝ)
 (sq:X*X=n • (1:Matrix I I ℝ))(weight:o*(1+a*n)=1):
 (-(o*a*p*w)) • (s+X *ᵥ c)+w • (G *ᵥ c)+
 (-(o*a) • (G*X-p • (1:Matrix I I ℝ))) *ᵥ (w • (s+X *ᵥ c))=
 o • (G *ᵥ (w • (c-a • (X *ᵥ s)))):=by
 have H:w-o*a*w*n=o*w:=by linear_combination -w*weight
 have XX:X *ᵥ (X *ᵥ c)=n • c:=by rw [Matrix.mulVec_mulVec,sq,Matrix.smul_mulVec,Matrix.one_mulVec]
 calc
  _=(w-o*a*w*n) • (G *ᵥ c)-(o*a*w) • (G *ᵥ (X *ᵥ s)):=by
    simp only [Matrix.smul_mulVec,Matrix.mulVec_smul,Matrix.sub_mulVec,Matrix.add_mulVec,
       Matrix.one_mulVec,←Matrix.mulVec_mulVec,Matrix.mulVec_add,smul_add,smul_sub,smul_smul,XX]
    module
  _=_:=by rw [H];simp only [Matrix.mulVec_smul,Matrix.mulVec_sub,smul_sub,smul_smul];module
end Algebra
theorem real_twistor{r:ℝ}(R:0<r)(x:X4)(s c:V)(μ:Fin 4):
 jet r x s c μ+conn r x μ *ᵥ realWave r x s c=omega r x • (gam (world μ) *ᵥ realTilde r x s c):=by
 have H:=real_twistor_alg (gam (world μ)) (slash x) s c (omega r x) (rootOmega r x)
  (1/(4*r^2)) (x μ) (sqNorm x) (actual_slash_sq x) (PestunS4.omega_weight R x)
 have E:logJet r x μ*rootOmega r x/2= -(omega r x*(1/(4*r^2))*x μ*rootOmega r x):=by unfold logJet;ring
 have F: -(omega r x/(4*r^2))= -(omega r x*(1/(4*r^2))):=by ring
 rw [actual_real_conn,jet,E,F]
 unfold realWave realTilde raw
 exact H

def c0(r:ℝ):V:=(1/(2*r):ℝ) • (lam *ᵥ north)
lemma actual_eps_read(r:ℝ)(x:X4):epsWave r x=realWave r x north (c0 r):=by
 simp [epsWave,realWave,raw,c0,Matrix.mulVec_smul]
lemma actual_tilde_read(r:ℝ)(x:X4):tildeWave r x=realTilde r x north (c0 r):=rfl
theorem actual_localizing_twistor{r:ℝ}(R:0<r)(x:X4)(μ:Fin 4):
 jet r x north (c0 r) μ+conn r x μ *ᵥ epsWave r x=
 omega r x • (gam (world μ) *ᵥ tildeWave r x):=by
 rw [actual_eps_read,actual_tilde_read]
 exact real_twistor R x _ _ _
theorem actual_localizing_derivative(r:ℝ)(x:X4)(μ:Fin 4):
 HasDerivAt (fun t=>epsWave r (path x μ t)) (jet r x north (c0 r) μ) 0:=by
 simp_rw [actual_eps_read]
 exact actual_real_jet r x _ _ _
#print axioms actual_real_conn
#print axioms actual_localizing_derivative
#print axioms actual_localizing_twistor
end AdS5CFT4.SUSY.PestunLocal
