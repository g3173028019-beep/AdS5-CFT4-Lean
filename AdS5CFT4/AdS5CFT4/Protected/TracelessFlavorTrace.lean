import AdS5CFT4.Protected.GaussianFlavorAdjoint
import AdS5CFT4.Protected.NonextremalOneBridge
import AdS5CFT4.Protected.TracelessOneBridge

/-! Literal coordinate realizations of flavor-tagged traceless matrices,
including their products, and their images under the true Gaussian
flavor-sum adjoint. The target is the *single* traceless adjoint, not
the full U(N) trace norm. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open Matrix MvPolynomial Finset
open AdS5CFT4.Protected.FlavorWick (sumFlavors eraseFlavors eval_sum eval_erase matFlavor)
open AdS5CFT4.Protected.TraceSplit (mat tr)
open scoped Classical

abbrev PZ(N:ℕ):=MvPolynomial (ZLabel N) ℂ
abbrev MZ(N:ℕ):=Matrix (Fin N) (Fin N) (PZ N)
def tMat(N:ℕ):Matrix (Fin N) (Fin N) (P N):=(Traceless.project N).toRingHom.mapMatrix (mat N)
def tTrace(N k:ℕ):P N:=Traceless.project N (tr N k)
def tFlavor(N:ℕ)(b:Bool):MZ N:=(rename (fun e:Edge N=>(b,e))).toRingHom.mapMatrix (tMat N)
def centeredFlavor{N:ℕ}(z:ZLabel N→ℂ)(b:Bool):Mat N:=tracelessPart (matFlavor z b)

lemma eval_tMat{N:ℕ}(z:Edge N→ℂ):
 (eval z).mapMatrix (tMat N)=tracelessPart (readMatrix N z):=by
 apply Matrix.ext;intro i j
 change eval z (Traceless.project N (X (i,j)))=_
 have E:AdS4CFT3.M2ActualProtectedTracePolynomialEvaluation.readMatrix (readMatrix N z)=z:=by funext e;rcases e with ⟨a,b⟩;rfl
 have H:=Traceless.eval_project (X (i,j)) (readMatrix N z)
 rw [E,eval_X] at H
 exact H
lemma eval_tTrace{N:ℕ}(z:Edge N→ℂ)(k:ℕ):eval z (tTrace N k)=Matrix.trace ((tracelessPart (readMatrix N z))^k):=by
 unfold tTrace
 have E:AdS4CFT3.M2ActualProtectedTracePolynomialEvaluation.readMatrix (readMatrix N z)=z:=by funext e;rcases e with ⟨a,b⟩;rfl
 rw [←E,Traceless.eval_project,TraceSplit.eval_tr,E]
lemma eval_tFlavor{N:ℕ}(z:ZLabel N→ℂ)(b:Bool):
 (eval z).mapMatrix (tFlavor N b)=centeredFlavor z b:=by
 ext i j
 change eval z (rename (fun e:Edge N=>(b,e)) (tMat N i j))=_
 rw [eval_rename]
 exact congrArg (fun M:Mat N=>M i j) (eval_tMat (z∘fun e=>(b,e)))
lemma tTrace_as_trace(N k:ℕ):tTrace N k=Matrix.trace ((tMat N)^k):=by
 unfold tTrace tr tMat
 rw [AddMonoidHom.map_trace]
 exact congrArg Matrix.trace (map_pow (Traceless.project N).toRingHom.mapMatrix (mat N) k)
lemma erase_tFlavor(N:ℕ)(b:Bool):
 (eraseFlavors (κ:=Bool)).toRingHom.mapMatrix (tFlavor N b)=tMat N:=by
 apply Matrix.ext;intro i j
 change rename Prod.snd (rename (fun e:Edge N=>(b,e)) (tMat N i j))=_
 rw [rename_rename]
 exact rename_id_apply _
lemma center_sum(N:ℕ)(Y Z:Mat N):tracelessPart (Y+Z)=tracelessPart Y+tracelessPart Z:=by
 simp [tracelessPart,Matrix.trace_add,add_div,add_smul]
 abel

def outgoing(N k:ℕ):PZ N:=sumFlavors (tTrace N k)
def incoming(N r q:ℕ):PZ N:=Matrix.trace ((tFlavor N false)^r*(tFlavor N true)^q)-
 C ((N:ℂ)⁻¹)*Matrix.trace ((tFlavor N false)^r)*Matrix.trace ((tFlavor N true)^q)

lemma eval_outgoing{N:ℕ}(z:ZLabel N→ℂ)(k:ℕ):
 eval z (outgoing N k)=Matrix.trace ((centeredFlavor z false+centeredFlavor z true)^k):=by
 rw [outgoing,FlavorWick.eval_sum,eval_tTrace]
 have H:readMatrix N (fun e=>∑k:Bool,z (k,e))=matFlavor z false+matFlavor z true:=by
  ext i j;simp [Fintype.sum_bool,readMatrix,matFlavor,add_comm]
 rw [H,center_sum]
 rfl
lemma eval_incoming{N:ℕ}(z:ZLabel N→ℂ)(r q:ℕ):
 eval z (incoming N r q)=Matrix.trace ((centeredFlavor z false)^r*(centeredFlavor z true)^q)-
 Matrix.trace ((centeredFlavor z false)^r)*Matrix.trace ((centeredFlavor z true)^q)/(N:ℂ):=by
 unfold incoming
 simp only [map_sub,map_mul,eval_C,AddMonoidHom.map_trace]
 change Matrix.trace ((eval z).mapMatrix ((tFlavor N false)^r*(tFlavor N true)^q))-
  (N:ℂ)⁻¹*Matrix.trace ((eval z).mapMatrix ((tFlavor N false)^r))*Matrix.trace ((eval z).mapMatrix ((tFlavor N true)^q))=_
 simp only [map_mul,map_pow,eval_tFlavor]
 ring
lemma erase_incoming(N r q:ℕ):eraseFlavors (incoming N r q)=tTrace N (r+q)-C ((N:ℂ)⁻¹)*tTrace N r*tTrace N q:=by
 apply MvPolynomial.funext;intro z
 rw [FlavorWick.eval_erase,eval_incoming]
 have H(b:Bool):centeredFlavor (fun j:Bool×Edge N=>z j.2) b=tracelessPart (readMatrix N z):=by rfl
 rw [H,H,←pow_add]
 simp only [map_sub,map_mul,eval_C,eval_tTrace]
 ring

#print axioms eval_outgoing
#print axioms eval_incoming
#print axioms erase_incoming
end AdS5CFT4.Protected.OneBridge
