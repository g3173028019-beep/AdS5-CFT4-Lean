import AdS5CFT4.Protected.HiddenTenGammaTaylor
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Actual finite multihomogeneous Taylor-jet extraction from the
six pair factors of the 4+6 generating function. Vertices are
four auxiliary a_i and edges (12),(34),(23),(14),(13),(24).
Every chosen power contributes the corresponding two true
monomial degrees, so the charge projection is a finite multigraph
degree problem. The finite jets use the actual convergent Gamma
binomial coefficients verified in HiddenTenGammaTaylor. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen
open Complex MvPolynomial Finset
open scoped Classical
abbrev Edge:=Fin 6
abbrev Vertex:=Fin 4
abbrev Expo:=Vertex→₀ℕ
abbrev Jet:=MvPolynomial Vertex ℂ
abbrev Config(M:ℕ):=Edge→Fin (M+1)

def ends:Edge→Vertex×Vertex:=![(0,1),(2,3),(1,2),(0,3),(0,2),(1,3)]
def edgeDegree(e:Edge):Expo:=Finsupp.single (ends e).1 1+Finsupp.single (ends e).2 1
def fullDegree{M:ℕ}(f:Config M):Expo:=∑e:Edge,(f e).val • edgeDegree e
def edgeTerm(M:ℕ)(g c:Edge→ℂ)(e:Edge)(k:Fin (M+1)):Jet:=
 monomial (k.val • edgeDegree e) (edgeCoeff (g e) (c e) k.val)
def fullJet(M:ℕ)(g c:Edge→ℂ):Jet:=∏e:Edge,∑k:Fin (M+1),edgeTerm M g c e k

lemma product_terms{M:ℕ}(g c:Edge→ℂ)(f:Config M)(s:Finset Edge):
 (∏e∈s,edgeTerm M g c e (f e))=monomial (∑e∈s,(f e).val • edgeDegree e)
 (∏e∈s,edgeCoeff (g e) (c e) (f e).val):=by
 induction s using Finset.induction_on with
 |empty=>simp [monomial_zero']
 |insert a s H IH=>
   rw [prod_insert H,IH,edgeTerm,monomial_mul,sum_insert H,prod_insert H]

theorem actual_charge_coeff{M:ℕ}(g c:Edge→ℂ)(q:Expo):
 (fullJet M g c).coeff q=∑f:Config M,if q=fullDegree f
    then ∏e:Edge,edgeCoeff (g e) (c e) (f e).val else 0:=by
 change (coeffAddMonoidHom q) (fullJet M g c)=_
 unfold fullJet
 rw [Fintype.prod_sum,map_sum]
 apply sum_congr rfl
 intro f _
 rw [product_terms g c f univ]
 change (monomial _ _ : Jet).coeff q = _
 rw [coeff_monomial,fullDegree]

/-- Read all four original monomial degrees. -/
theorem four_rows{M:ℕ}(f:Config M):
 fullDegree f 0=(f 0).val+(f 3).val+(f 4).val ∧
 fullDegree f 1=(f 0).val+(f 2).val+(f 5).val ∧
 fullDegree f 2=(f 1).val+(f 2).val+(f 4).val ∧
 fullDegree f 3=(f 1).val+(f 3).val+(f 5).val:=by
 simp [fullDegree,edgeDegree,ends,Fin.sum_univ_succ,Finsupp.sum_apply,Finsupp.single_apply,
   Finsupp.smul_apply,nsmul_eq_mul,add_assoc]

def q22pp(q:ℕ):Expo:=Finsupp.single 2 q+Finsupp.single 3 q
def q3333:Expo:=Finsupp.single 0 1+Finsupp.single 1 1+Finsupp.single 2 1+Finsupp.single 3 1
def pairedConfig(q:ℕ):Config q:=fun e=>if e=1 then ⟨q,by omega⟩ else 0

theorem degree_paired(q:ℕ):fullDegree (pairedConfig q)=q22pp q:=by
 ext i
 obtain ⟨A,B,C,D⟩:=four_rows (pairedConfig q)
 fin_cases i <;>simp_all [q22pp,pairedConfig,Finsupp.single_apply]

theorem unique_paired(q:ℕ)(f:Config q)(H:fullDegree f=q22pp q):f=pairedConfig q:=by
 obtain ⟨A,B,C,D⟩:=four_rows f
 rw [H] at A B C D
 simp [q22pp,Finsupp.single_apply] at A B C D
 funext i
 apply Fin.ext
 fin_cases i
 · change (f 0).val=0;omega
 · change (f 1).val=q;omega
 · change (f 2).val=0;omega
 · change (f 3).val=0;omega
 · change (f 4).val=0;omega
 · change (f 5).val=0;omega

theorem arbitrary_22pp_charge(q:ℕ)(g c:Edge→ℂ):
 (fullJet q g c).coeff (q22pp q)=
 ∏e:Edge,edgeCoeff (g e) (c e) (pairedConfig q e).val:=by
 rw [actual_charge_coeff]
 have E(f:Config q):q22pp q=fullDegree f ↔ f=pairedConfig q:=by
  constructor
  · exact fun H=>unique_paired q f H.symm
  · rintro rfl;exact (degree_paired q).symm
 simp_rw [E]
 simp

def maskA:Config 1:=![1,1,0,0,0,0]
def maskB:Config 1:=![0,0,1,1,0,0]
def maskC:Config 1:=![0,0,0,0,1,1]

lemma degree_A:fullDegree maskA=q3333:=by
 ext i
 obtain ⟨A,B,C,D⟩:=four_rows maskA
 fin_cases i <;>simp_all [q3333,maskA,Finsupp.single_apply]
lemma degree_B:fullDegree maskB=q3333:=by
 ext i
 obtain ⟨A,B,C,D⟩:=four_rows maskB
 fin_cases i <;>simp_all [q3333,maskB,Finsupp.single_apply]
lemma degree_C:fullDegree maskC=q3333:=by
 ext i
 obtain ⟨A,B,C,D⟩:=four_rows maskC
 fin_cases i <;>simp_all [q3333,maskC,Finsupp.single_apply]

theorem classify_3333(f:Config 1)(H:fullDegree f=q3333):f=maskA∨f=maskB∨f=maskC:=by
 obtain ⟨A,B,C,D⟩:=four_rows f
 rw [H] at A B C D
 simp [q3333,Finsupp.single_apply] at A B C D
 by_cases H0:(f 0).val=1
 · left
   funext i
   apply Fin.ext
   fin_cases i <;>simp [maskA] <;>omega
 · by_cases H3:(f 3).val=1
   · right;left
     funext i
     apply Fin.ext
     fin_cases i <;>simp [maskB] <;>omega
   · right;right
     funext i
     apply Fin.ext
     fin_cases i <;>simp [maskC] <;>omega

theorem three_3333_terms(g c:Edge→ℂ):
 (fullJet 1 g c).coeff q3333=
 (∏e:Edge,edgeCoeff (g e) (c e) (maskA e).val)+
 (∏e:Edge,edgeCoeff (g e) (c e) (maskB e).val)+
 (∏e:Edge,edgeCoeff (g e) (c e) (maskC e).val):=by
 rw [actual_charge_coeff]
 have M:(univ.filter (fun f:Config 1=>q3333=fullDegree f))={maskA,maskB,maskC}:=by
  ext f
  simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
  constructor
  · intro H;exact classify_3333 f H.symm
  · rintro (rfl|rfl|rfl)
    · exact degree_A.symm
    · exact degree_B.symm
    · exact degree_C.symm
 have AB:maskA≠maskB:=by intro H;have E:=congrArg (fun f:Config 1=>f 0) H;norm_num [maskA,maskB] at E
 have AC:maskA≠maskC:=by intro H;have E:=congrArg (fun f:Config 1=>f 0) H;norm_num [maskA,maskC] at E
 have BC:maskB≠maskC:=by intro H;have E:=congrArg (fun f:Config 1=>f 2) H;norm_num [maskB,maskC] at E
 rw [←sum_filter,M,sum_insert (by simp [AB,AC]),sum_insert (by simp [BC]),sum_singleton]
 abel

#print axioms actual_charge_coeff
#print axioms arbitrary_22pp_charge
#print axioms three_3333_terms
end AdS5CFT4.Protected.HiddenTen
