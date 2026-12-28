
import AdS5CFT4.SUSY.IndexBPSLetters
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.SpecificLimits.Normed
/-! # Four-fugacity N=4 single-letter index, including the Weyl relation
Work first on the spin cover, p=x², q=y², Yᵢ=uᵢ² and u₁u₂u₃=xy.
The monomials come from the physical J₁=j_L+j_R, J₂=j_L−j_R and R weights.
The components of the free right-Weyl equation are *not* two independent
subtractions: its one surviving component D₋ψ₊±D₊ψ₋ generates one free
derivative module. Its fermionic sign means removal contributes +pq.
Compare hep-th/0510251 (4.2–3). -/
open Finset Filter
noncomputable section
namespace AdS5CFT4.SUSY.OneLetter
open IndexQ
def mono(x y:ℂ)(u:Fin 3→ℂ)(j:Letter):ℂ:=
  let c:=quantum j
  x^(c.left+c.right)*y^(c.left-c.right)*∏i,u i^(c.r i)
def pair(u:Fin 3→ℂ)(i:Fin 3):ℂ:=![u 1*u 2,u 0*u 2,u 0*u 1] i
theorem scalar (x y:ℂ)(u:Fin 3→ℂ)(i:Fin 3):mono x y u (.scalar i true)=u i^2:=by
  fin_cases i <;>norm_num [mono,quantum,sgn,Fin.prod_univ_three,Pi.single_apply]
theorem spinor (x y:ℂ)(u:Fin 3→ℂ)(n:∀i,u i≠0)(s:u 0*u 1*u 2=x*y)(i:Fin 3):
    mono x y u (.leftW i.succ true)=pair u i^2:=by
  fin_cases i <;>norm_num [mono,quantum,spinW,sgn,Fin.prod_univ_three,pair] <;>
    rw [←s] <;>field_simp [n 0,n 1,n 2] <;>ring
theorem conjugate (x y:ℂ)(u:Fin 3→ℂ)(a:x≠0)(b:y≠0)(s:u 0*u 1*u 2=x*y)(up:Bool):
    mono x y u (.rightW 0 up)=(if up then x^2 else y^2):=by
  cases up <;>norm_num [mono,quantum,spinW,sgn,Fin.prod_univ_three] <;>
    field_simp [a,b] <;>linear_combination (norm:=ring_nf) s

theorem photon(x y:ℂ)(u:Fin 3→ℂ):mono x y u (.selfdual 2)=x^2*y^2:=by
  simp [mono,quantum,mag]
theorem derivatives(x y:ℂ)(u:Fin 3→ℂ)(up:Bool):mono x y u (.derivative true up)=(if up then x^2 else y^2):=by
  cases up <;>norm_num [mono,quantum,sgn,Fin.prod_univ_three]

abbrev D:=MvPolynomial (Fin 2) ℂ
/-- Sign convention from the antisymmetric spinor metric ε. -/
def relation(v:D):D×D:=(MvPolynomial.X 1*v,-MvPolynomial.X 0*v)
theorem no_syzygy:Function.Injective relation:=by
  intro v w h
  have p:=congrArg Prod.fst h
  exact mul_left_cancel₀ (MvPolynomial.X_ne_zero (R:=ℂ) (1:Fin 2)) p
theorem eom_weight {x y:ℂ}(a:x≠0)(b:y≠0)(u:Fin 3→ℂ)(s:u 0*u 1*u 2=x*y):
    let w:=mono x y u
    w (.derivative true false)*w (.rightW 0 true)=x^2*y^2 ∧
    w (.derivative true true)*w (.rightW 0 false)=x^2*y^2:=by
  dsimp only;rw [derivatives,derivatives,conjugate x y u a b s,conjugate x y u a b s];simp [mul_comm]

def numer(p q:ℂ)(Y:Fin 3→ℂ):= (∑i,Y i)-(∑i,pair Y i)-p-q+2*p*q
def physical(x y:ℂ)(u:Fin 3→ℂ):=
  let w:=mono x y u
  (∑i,w (.scalar i true))-(∑i:Fin 3,w (.leftW i.succ true))-w (.rightW 0 true)-w (.rightW 0 false)+
    w (.selfdual 2)+w (.derivative true true)*w (.rightW 0 false)
theorem letter_count {x y:ℂ}(a:x≠0)(b:y≠0)(u:Fin 3→ℂ)(n:∀i,u i≠0)(s:u 0*u 1*u 2=x*y):
    physical x y u=numer (x^2) (y^2) (fun i↦u i^2):=by
  simp only [physical,scalar,spinor _ _ _ n s,conjugate _ _ _ a b s,photon,derivatives,numer,if_true,if_false,Bool.false_eq_true]
  simp [Fin.sum_univ_three,pair];ring
def f(p q:ℂ)(Y:Fin 3→ℂ):=numer p q Y/((1-p)*(1-q))
theorem tower {p q:ℂ}(a:‖p‖<1)(b:‖q‖<1)(Y:Fin 3→ℂ):
    (∑' n:ℕ×ℕ,numer p q Y*(p^n.1*q^n.2))=f p q Y:=by
  have X:=hasSum_geometric_of_norm_lt_one a;have B:=hasSum_geometric_of_norm_lt_one b
  have U:Summable (fun n:ℕ↦‖p^n‖):=by simpa using (summable_geometric_of_lt_one (norm_nonneg p) a)
  have V:Summable (fun n:ℕ↦‖q^n‖):=by simpa using (summable_geometric_of_lt_one (norm_nonneg q) b)
  rw [tsum_mul_left,(X.mul B (summable_mul_of_summable_norm U V)).tsum_eq];simp only [f,div_eq_mul_inv,mul_inv_rev];ring
theorem factor {p q:ℂ}(a:p≠1)(b:q≠1)(Y:Fin 3→ℂ)(bal:Y 0*Y 1*Y 2=p*q):
    1-f p q Y=((1-Y 0)*(1-Y 1)*(1-Y 2))/((1-p)*(1-q)):=by
  unfold f numer; simp only [Fin.sum_univ_three];unfold pair;simp;field_simp [sub_ne_zero.mpr a.symm,sub_ne_zero.mpr b.symm];linear_combination (norm:=ring_nf) bal
#print axioms letter_count
#print axioms no_syzygy
#print axioms tower
#print axioms factor
end AdS5CFT4.SUSY.OneLetter
