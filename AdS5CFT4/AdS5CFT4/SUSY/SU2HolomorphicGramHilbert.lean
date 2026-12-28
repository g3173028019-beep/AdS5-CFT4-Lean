import AdS5CFT4.SUSY.SU2HolomorphicTraceHilbertBound
import AdS5CFT4.SUSY.SU2HolomorphicFlavorHilbert

/-! True absolute Hilbert series of the normal-form label
set. The six independent exponents here are upper-bound
labels; no independence of Gram monomials is assumed. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2Holomorphic
open Real Finset Filter
open scoped BigOperators Topology

lemma positive_product_general {ι κ:Type*}{f:ι→ℝ}{g:κ→ℝ}{A B:ℝ}
    (F:HasSum f A)(G:HasSum g B)(P:∀a,0≤f a)(Q:∀b,0≤g b):
    HasSum (fun p:ι×κ=>f p.1*g p.2) (A*B):=by
  apply F.mul G
  apply (summable_prod_of_nonneg (fun p=>mul_nonneg (P p.1) (Q p.2))).mpr
  refine ⟨fun a=>(G.mul_left (f a)).summable,?_⟩
  have J(a:ι):∑'b,g b*f a=B*f a:=(G.mul_right _).tsum_eq
  have K(a:ι):∑'b,f a*g b=f a*B:=(G.mul_left _).tsum_eq
  simp_rw [K]
  exact F.summable.mul_right _

def gramGeom(n:ℕ)(x:ℝ)(e:Fin n→ℕ):ℝ:=x^(∑i,e i)

lemma gramGeom_nonneg(n:ℕ){x:ℝ}(X:0≤x)(e:Fin n→ℕ):0≤gramGeom n x e:=pow_nonneg X _

theorem actual_gram_geom(n:ℕ){x:ℝ}(X:0≤x)(H:x<1):
    HasSum (gramGeom n x) (((1-x)⁻¹)^n):=by
  induction n with
  |zero=>
    convert (hasSum_fintype (gramGeom 0 x)) using 1
    simp [gramGeom]
  |succ n ih=>
    have G:=hasSum_geometric_of_lt_one X H
    have P:=positive_product_general G ih (fun a=>pow_nonneg X a) (gramGeom_nonneg n X)
    let E:ℕ×(Fin n→ℕ)≃(Fin (n+1)→ℕ):=Fin.consEquiv (fun _=>ℕ)
    have J:HasSum (fun p:ℕ×(Fin n→ℕ)=>gramGeom (n+1) x (E p))
        (((1-x)⁻¹)^n.succ):=by
      rw [pow_succ']
      apply P.congr_fun
      intro p
      unfold gramGeom E
      simp [Fin.consEquiv_apply,Fin.sum_univ_succ,pow_add]
    have S:Summable (gramGeom (n+1) x):=E.summable_iff.mp J.summable
    have W:(∑' e,gramGeom (n+1) x e)=(((1-x)⁻¹)^n.succ):=
      (E.tsum_eq (gramGeom (n+1) x)).symm.trans J.tsum_eq
    have Z:=S.hasSum
    rw [W] at Z
    exact Z

abbrev GramPowers:=(Fin 6→ℕ)×Bool

def gramPowerWeight(p:GramPowers):ℕ:=basisWeight p.1 p.2
def gramPowerTerm(t:ℝ)(p:GramPowers):ℝ:=t^gramPowerWeight p

theorem actual_gram_hilbert{t:ℝ}(T:0<t)(H:t<1):
    HasSum (gramPowerTerm t) ((1+t^3)/(1-t^2)^6):=by
  have G:=actual_gram_geom 6 (sq_nonneg t) (pow_lt_one₀ T.le H (by decide:2≠0))
  let v:Bool→ℝ:=fun b=>if b then t^3 else 1
  have V:HasSum v (1+t^3):=by
    convert hasSum_fintype v using 1
    simp [v,Fintype.sum_bool,add_comm]
  have P:=positive_product_general G V (gramGeom_nonneg 6 (sq_nonneg t))
    (fun b=>by cases b <;>simp [v,pow_nonneg T.le])
  have Q:HasSum (gramPowerTerm t) (((1-t^2)⁻¹)^6*(1+t^3)):=by
    apply P.congr_fun
    intro p
    unfold gramPowerTerm gramPowerWeight basisWeight gramGeom v
    cases p.2 <;> simp [pow_add,pow_mul]
  convert Q using 1
  rw [div_eq_mul_inv,inv_pow,mul_comm]

#print axioms actual_gram_geom
#print axioms actual_gram_hilbert
end AdS5CFT4.SUSY.SU2Holomorphic
