import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Tactic

/-! # Proper-radial diagonal wall geometry, valid for any finite number of flat directions
Use the actual signed metric gᵢᵢ=zᵢ and uᵢ=zᵢ'/(2zᵢ) without assuming
all warp factors equal. The distinguished none index is the radial proper
length coordinate. This is a tensor identity, not a putative BPS flow. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticWall
open Matrix
open scoped BigOperators
variable {ι:Type} [Fintype ι] [DecidableEq ι]
def diag (z:ι→ℝ):Option ι→ℝ | none=>1 | some i=>z i
def grid (z:ι→ℝ) (a b:Option ι):=if a=b then diag z a else 0
def dgrid (z u:ι→ℝ) (a b c:Option ι):ℝ:=
  match a,b,c with | none,some i,some j=>if i=j then 2*z i*u i else 0 | _,_,_=>0
def raised (z u:ι→ℝ) (k a b:Option ι):=
  (dgrid z u a k b+dgrid z u b k a-dgrid z u k a b)/(2*diag z k)
def ch (z u:ι→ℝ):Option ι→Option ι→Option ι→ℝ
  | none,some i,some j=>if i=j then -z i*u i else 0
  | some k,none,some j=>if k=j then u k else 0
  | some k,some i,none=>if k=i then u k else 0
  | _,_,_=>0
theorem inverse_metric (z:ι→ℝ) (h:∀i,z i≠0) (a b:Option ι):
    (∑k, (if a=k then (diag z a)⁻¹ else 0)*grid z k b)=if a=b then 1 else 0:=by
  classical
  have e:diag z a≠0:=by cases a <;>simp [diag,h]
  by_cases q:a=b <;> simp [grid,ite_mul,q,e] <;>subst_vars <;>simp [e]
theorem connection (z u:ι→ℝ) (h:∀i,z i≠0) (k a b:Option ι):
    raised z u k a b=ch z u k a b:=by
  cases k <;>cases a <;>cases b <;>simp [raised,dgrid,diag,ch,h]
  all_goals split_ifs <;> subst_vars <;> simp_all [h] <;>field_simp [h] <;>ring
def ch1 (z u v:ι→ℝ):Option ι→Option ι→Option ι→ℝ
  | none,some i,some j=>if i=j then -z i*(v i+2*(u i)^2) else 0
  | some k,none,some j=>if k=j then v k else 0
  | some k,some i,none=>if k=i then v k else 0
  | _,_,_=>0
theorem actual_connection_jet {z u:ℝ→ι→ℝ} {x:ℝ} (v:ι→ℝ)
    (Z:∀i,HasDerivAt (fun t=>z t i) (2*z x i*u x i) x)
    (U:∀i,HasDerivAt (fun t=>u t i) (v i) x) (k a b:Option ι):
    HasDerivAt (fun t=>ch (z t) (u t) k a b) (ch1 (z x) (u x) v k a b) x:=by
  cases k <;>cases a <;>cases b <;> simp [ch,ch1,hasDerivAt_const]
  all_goals split_ifs <;> subst_vars <;> first | apply hasDerivAt_const | apply U | apply ((Z _).mul (U _)).neg.congr_deriv;ring
def traceC (z u:ι→ℝ) (a:Option ι):=∑k:Option ι,ch z u k a k
theorem traceCh (z u:ι→ℝ) (a:Option ι):
    traceC z u a=if a=none then ∑i,u i else 0:=by cases a <;>simp [traceC,Fintype.sum_option,ch]
def quadratic (z u:ι→ℝ) (a b:Option ι):=∑k:Option ι,∑l:Option ι,ch z u k b l*ch z u l a k
theorem quadratic_rr (z u:ι→ℝ):quadratic z u none none=∑i,(u i)^2:=by
  simp [quadratic,Fintype.sum_option,ch,mul_ite,ite_mul,pow_two]
theorem quadratic_rf (z u:ι→ℝ) (i:ι):
    quadratic z u none (some i)=0 ∧ quadratic z u (some i) none=0:=by
  simp [quadratic,Fintype.sum_option,ch]
theorem quadratic_ff (z u:ι→ℝ) (i j:ι):
    quadratic z u (some i) (some j)=if i=j then -2*z i*(u i)^2 else 0:=by
  classical
  by_cases e:i=j
  · subst j;simp [quadratic,Fintype.sum_option,ch,ite_mul,mul_ite];ring
  · simp [quadratic,Fintype.sum_option,ch,ite_mul,mul_ite,e,Ne.symm e]
/-- R_ab = ∂_kΓ^k_ab − ∂_bΓ^k_ak + Γ^k_klΓ^l_ab − Γ^k_blΓ^l_ak.
The only nonzero coordinate derivative is the genuine proper-radial jet. -/
def ric (z u v:ι→ℝ) (a b:Option ι):=
  ch1 z u v none a b-(if b=none then ∑k:Option ι,ch1 z u v k a k else 0)
  +(∑l:Option ι,traceC z u l*ch z u l a b)-quadratic z u a b
theorem ricci_rr (z u v:ι→ℝ):ric z u v none none= -(∑i,v i)-(∑i,(u i)^2):=by
  simp [ric,Fintype.sum_option,ch1,ch,quadratic_rr]
theorem ricci_rf (z u v:ι→ℝ) (i:ι):
    ric z u v none (some i)=0 ∧ ric z u v (some i) none=0:=by
  simp [ric,Fintype.sum_option,ch1,ch,traceCh,(quadratic_rf z u i).1,(quadratic_rf z u i).2]
theorem ricci_ff (z u v:ι→ℝ) (i j:ι):
    ric z u v (some i) (some j)=if i=j then -z i*(v i+(∑a,u a)*u i) else 0:=by
  by_cases e:i=j
  · subst j;simp [ric,Fintype.sum_option,ch1,ch,quadratic_ff,traceCh];ring
  · simp [ric,Fintype.sum_option,ch1,ch,quadratic_ff,traceCh,e]
#print axioms connection
#print axioms actual_connection_jet
#print axioms ricci_rr
#print axioms ricci_ff
end AdS5CFT4.Gauge.MagneticWall
