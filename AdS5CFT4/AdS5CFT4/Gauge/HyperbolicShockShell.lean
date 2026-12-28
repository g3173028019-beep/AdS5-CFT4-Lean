import AdS5CFT4.Gauge.ChaosNullShell
import AdS5CFT4.Gauge.RindlerHyperbolic
/-! Exact null embedding junction in 5d with H³ cross section.
Keep the true horospherical metric γ=diag(1,e^{2s},e^{2s});
its angular connection contributes to the horizon trace. -/
noncomputable section
namespace AdS5CFT4.Gauge.HyperbolicShock
open AdS5CFT4.Moduli.Black Real
open Ix
open scoped BigOperators
def diagH (s:ℝ)(i:Fin 3):ℝ:=![1,exp (2*s),exp (2*s)] i
lemma diagH_pos(s:ℝ)(i:Fin 3):0<diagH s i:=by fin_cases i <;>simp [diagH,exp_pos]
def diagSlope(s:ℝ)(i:Fin 3):ℝ:=![0,2*exp (2*s),2*exp (2*s)] i
theorem diagH_jet(s:ℝ)(i:Fin 3):HasDerivAt (fun p=>diagH p i) (diagSlope s i) s:=by
  fin_cases i
  · exact hasDerivAt_const _ _
  · simpa [diagH,diagSlope,mul_comm] using ((hasDerivAt_id' s).const_mul 2).exp
  · simpa [diagH,diagSlope,mul_comm] using ((hasDerivAt_id' s).const_mul 2).exp
def cov (A B s:ℝ):Ix→Ix→ℝ
 | v,r|r,v=>A | x i,x j=>if i=j then B*diagH s i else 0 | _,_=>0
def inv (A B s:ℝ):Ix→Ix→ℝ
 | v,r|r,v=>A⁻¹ | x i,x j=>if i=j then (B*diagH s i)⁻¹ else 0 | _,_=>0
theorem inverse {A B:ℝ}(a:A≠0)(b:B≠0)(s:ℝ)(i j:Ix):
    sum5 (fun k=>inv A B s i k*cov A B s k j)=if i=j then 1 else 0:=by
  cases i <;>cases j <;>simp [cov,inv,sum5,ite_mul,a,b]
  split_ifs with h
  · subst_vars
    field_simp [b,(diagH_pos _ _).ne']
  · rfl
def dCov (A B Ap Bp V s:ℝ)(i j k:Ix):ℝ:=
  if i=v then V*cov Ap Bp s j k else
    match i,j,k with
    | x l,x m,x n=>if l=0 ∧ m=n then B*diagSlope s m else 0
    | _,_,_=>0
def rhoPath(V:ℝ)(i:Ix)(z:ℝ):ℝ:=(if i=v then z else 0)*(V+(if i=r then z else 0))
def sPath(s:ℝ)(i:Ix)(z:ℝ):ℝ:=s+(if i=x 0 then z else 0)
lemma rho_jet(V:ℝ)(i:Ix):HasDerivAt (rhoPath V i) (if i=v then V else 0) 0:=by
  by_cases E:i=v
  · subst i
    rw [if_pos rfl,show rhoPath V v=(fun z=>z*V) by funext z;simp [rhoPath]]
    simpa using (hasDerivAt_id' (0:ℝ)).mul_const V
  · rw [if_neg E,show rhoPath V i=(fun _ =>0) by funext z;simp [rhoPath,E]]
    exact hasDerivAt_const _ _
lemma s_jet(s:ℝ)(i:Ix):HasDerivAt (sPath s i) (if i=x 0 then 1 else 0) 0:=by
  by_cases E:i=x 0
  · subst i
    rw [if_pos rfl,show sPath s (x 0)=(fun z=>s+z) by funext z;simp [sPath]]
    simpa using (hasDerivAt_const (0:ℝ) s).fun_add (hasDerivAt_id' (0:ℝ))
  · rw [if_neg E,show sPath s i=(fun _=>s) by funext z;simp [sPath,E]]
    exact hasDerivAt_const _ _
lemma rho_zero(V:ℝ)(i:Ix):rhoPath V i 0=0:=by simp [rhoPath]
lemma s_zero(s:ℝ)(i:Ix):sPath s i 0=s:=by simp [sPath]
theorem actual_metric_jets {A B:ℝ→ℝ} {Ap Bp:ℝ}
    (a:HasDerivAt A Ap 0)(b:HasDerivAt B Bp 0)(V s:ℝ)(i j k:Ix):
    HasDerivAt (fun z=>cov (A (rhoPath V i z)) (B (rhoPath V i z)) (sPath s i z) j k)
      (dCov (A 0) (B 0) Ap Bp V s i j k) 0:=by
  have aa:HasDerivAt A Ap (rhoPath V i 0):=by rw [rho_zero];exact a
  have bb:HasDerivAt B Bp (rhoPath V i 0):=by rw [rho_zero];exact b
  have J:HasDerivAt (fun z=>A (rhoPath V i z)) (Ap*(if i=v then V else 0)) 0:=aa.comp 0 (rho_jet V i)
  have K:HasDerivAt (fun z=>B (rhoPath V i z)) (Bp*(if i=v then V else 0)) 0:=bb.comp 0 (rho_jet V i)
  have S(l:Fin 3):HasDerivAt (fun z=>diagH (sPath s i z) l)
      (diagSlope s l*(if i=x 0 then 1 else 0)) 0:=by
    have H:HasDerivAt (fun p=>diagH p l) (diagSlope s l) (sPath s i 0):=by rw [s_zero];exact diagH_jet s l
    exact H.comp 0 (s_jet s i)
  cases j <;>cases k
  all_goals try {apply J.congr_deriv;cases i <;>simp [dCov,cov] <;>ring}
  all_goals try {cases i <;>simp [dCov,cov] <;>exact hasDerivAt_const _ _}
  rename_i m n
  by_cases E:m=n
  · subst n
    have H:=K.mul (S m)
    change HasDerivAt (fun z=>B (rhoPath V i z)*diagH (sPath s i z) m) _ 0 at H
    simp only [cov,ite_true]
    apply H.congr_deriv
    rw [rho_zero,s_zero]
    cases i <;>simp [dCov,cov]
    all_goals try split_ifs
    all_goals ring
  · simp only [cov,if_neg E]
    apply (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_deriv
    cases i <;>simp [dCov,cov,E]
def gamma(A B Ap Bp V s:ℝ)(k i j:Ix):ℝ:=
  sum5 (fun l=>inv A B s k l/2*(dCov A B Ap Bp V s i l j+dCov A B Ap Bp V s j l i-dCov A B Ap Bp V s l i j))
def tangent(g:Fin 3→ℝ)(i:Fin 3):Ix→ℝ
 | v=>0 | r=>g i | x j=>if i=j then 1 else 0
def normal (A B s:ℝ)(g:Fin 3→ℝ):Ix→ℝ
 | v=>A*(∑i,g i^2/diagH s i)/(2*B) | r=> -1 | x i=>g i
theorem induced(A B s:ℝ)(g:Fin 3→ℝ)(i j:Fin 3):
    sum5 (fun a=>sum5 (fun b=>cov A B s a b*tangent g i a*tangent g j b))=
      if i=j then B*diagH s i else 0:=by
  simp [sum5,cov,tangent,mul_ite,ite_mul,Finset.sum_ite_eq',Finset.sum_ite_eq,eq_comm]
theorem null_normal {A B:ℝ}(a:A≠0)(b:B≠0)(s:ℝ)(g:Fin 3→ℝ):
    normal A B s g r= -1 ∧ (∀i,sum5 (fun k=>normal A B s g k*tangent g i k)=0) ∧
      sum5 (fun i=>sum5 (fun j=>inv A B s i j*normal A B s g i*normal A B s g j))=0:=by
  refine ⟨rfl,?_,?_⟩
  · intro i;simp [sum5,normal,tangent,mul_ite]
  · norm_num [sum5,normal,inv,Fin.sum_univ_three,diagH]
    field_simp [a,b,(exp_pos (2*s)).ne'] <;>ring
#print axioms actual_metric_jets
#print axioms inverse
#print axioms null_normal
end AdS5CFT4.Gauge.HyperbolicShock
