import AdS5CFT4.Protected.Nonextremal334TraceRead
import AdS5CFT4.Perturbative.BetheColorOrbitCount

/-! Nonextremal 3,3,4 network with genuinely different flavor
assignment from the known half-BPS 334 graph. The two length-3
operators each contain one anti-X, one anti-Z and conjugate
Y flavors; the length-4 parent has two X and two Z. The two
cubic orientations and the two quartic cyclic types are
retained separately. All Gaussian label matchings are the
four flavor-preserving bijections, checked before any color
count. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Bethe334
open Finset MeasureTheory
open AdS5CFT4.Protected.Nonextremal334 (cyclic flavor pairPerm pair_preserves pairOnSum validEquiv Label Color)
open AdS5CFT4.Protected.ColorLoops (consistent cycles coloring_count)
open AdS5CFT4.Protected.FlavorWick (sew actual_sewing actual_L1)
open scoped Classical ComplexConjugate

def ps(c:Bool):Fin 5→Fin 10:=if c then ![3,6,8,7,9] else ![3,6,7,8,9]
def ms(a b:Bool):Fin 5→Fin 10:=
  ![0,if a then 2 else 1,if b then 5 else 4,if a then 1 else 2,if b then 4 else 5]

def mixedSite(a b c:Bool):(Fin 5⊕Fin 5)≃Fin 10 where
  toFun:=Sum.elim (ps c) (ms a b)
  invFun:=![Sum.inr 0,if a then Sum.inr 3 else Sum.inr 1,
    if a then Sum.inr 1 else Sum.inr 3,Sum.inl 0,
    if b then Sum.inr 4 else Sum.inr 2,if b then Sum.inr 2 else Sum.inr 4,
    Sum.inl 1,if c then Sum.inl 3 else Sum.inl 2,if c then Sum.inl 2 else Sum.inl 3,Sum.inl 4]
  left_inv:=by intro i;cases a <;>cases b <;>cases c <;>cases i <;>rename_i j <;>fin_cases j <;>decide
  right_inv:=by intro i;cases a <;>cases b <;>cases c <;>fin_cases i <;>decide

def alpha(a b c:Bool)(p:Equiv.Perm (Fin 5)):Equiv.Perm (Fin 10):=
  (mixedSite a b c).symm.trans ((pairOnSum p).trans (mixedSite a b c))
def loop(a b c:Bool)(p:Equiv.Perm (Fin 5)):Equiv.Perm (Fin 10):=cyclic*alpha a b c p

lemma alpha_plus(a b c:Bool)(p:Equiv.Perm (Fin 5))(i:Fin 5):
    alpha a b c p (ps c i)=ms a b (p.symm i):=by
  change alpha a b c p (mixedSite a b c (Sum.inl i))=mixedSite a b c (Sum.inr (p.symm i))
  simp [alpha,pairOnSum]
lemma alpha_minus(a b c:Bool)(p:Equiv.Perm (Fin 5))(i:Fin 5):
    alpha a b c p (ms a b i)=ps c (p i):=by
  change alpha a b c p (mixedSite a b c (Sum.inr i))=mixedSite a b c (Sum.inl (p i))
  simp [alpha,pairOnSum]

def plus{N:ℕ}(c:Bool)(u:Color N)(i:Fin 5):Label N:=(flavor i,u (ps c i),u (cyclic (ps c i)))
def minus{N:ℕ}(a b:Bool)(u:Color N)(i:Fin 5):Label N:=(flavor i,u (cyclic (ms a b i)),u (ms a b i))

lemma sewing_flavor{N:ℕ}(a b c:Bool)(u:Color N)(p:Equiv.Perm (Fin 5))
    (h:plus c u∘p=minus a b u):flavor∘p=flavor:=by
  funext i
  exact congrArg Prod.fst (congrFun h i)

theorem actual_sewing_iff{N:ℕ}(a b c:Bool)(u:Color N)(p:Equiv.Perm (Fin 5))
    (hp:flavor∘p=flavor):plus c u∘p=minus a b u↔consistent (loop a b c p) u:=by
  constructor
  · intro h k
    obtain ⟨j,rfl⟩:=(mixedSite a b c).surjective k
    cases j with
    | inl i=>
      have H:=congrArg (fun a:Label N=>a.2.1) (congrFun h (p.symm i))
      change u (ps c (p (p.symm i)))=u (cyclic (ms a b (p.symm i))) at H
      rw [p.apply_symm_apply] at H
      change u (cyclic (alpha a b c p (ps c i)))=u (ps c i)
      rw [alpha_plus]
      exact H.symm
    | inr i=>
      have H:=congrArg (fun a:Label N=>a.2.2) (congrFun h i)
      change u (cyclic (ps c (p i)))=u (ms a b i) at H
      change u (cyclic (alpha a b c p (ms a b i)))=u (ms a b i)
      rw [alpha_minus]
      exact H
  · intro h
    funext i
    apply Prod.ext
    · exact congrFun hp i
    · apply Prod.ext
      · have A:=h (ps c (p i))
        change u (cyclic (alpha a b c p (ps c (p i))))=u (ps c (p i)) at A
        rw [alpha_plus,p.symm_apply_apply] at A
        exact A.symm
      · have A:=h (ms a b i)
        change u (cyclic (alpha a b c p (ms a b i)))=u (ms a b i) at A
        rw [alpha_minus] at A
        exact A

lemma sew_four{N:ℕ}(a b c:Bool)(u:Color N):
    sew (plus c u) (minus a b u)=∑ij:Bool×Bool,if consistent (loop a b c (pairPerm ij.1 ij.2)) u then 1 else 0:=by
  calc
    _=(∑p:Equiv.Perm (Fin 5),if flavor∘p=flavor then (if plus c u∘p=minus a b u then 1 else 0) else 0):=by
      unfold sew
      apply sum_congr rfl
      intro p hp
      by_cases hm:plus c u∘p=minus a b u
      · simp [hm,sewing_flavor a b c u p hm]
      · simp [hm]
    _=(∑p:{p:Equiv.Perm (Fin 5)//flavor∘p=flavor},if plus c u∘p.val=minus a b u then 1 else 0):=by
      rw [←sum_filter,←sum_subtype_eq_sum_filter,subtype_univ]
    _=_:=by
      rw [←Equiv.sum_comp validEquiv]
      apply sum_congr rfl
      intro ij hij
      change (if plus c u∘pairPerm ij.1 ij.2=minus a b u then 1 else 0)=_
      simp only [actual_sewing_iff a b c u _ (pair_preserves _ _)]

def density{N:ℕ}(a b c:Bool)(u:Color N)(X:Label N→ℂ):ℂ:=
  conj (∏i:Fin 5,X (minus a b u i))*(∏i:Fin 5,X (plus c u i))
def chart(N:ℕ)(a b c:Bool):ℂ:=
  ∫X,∑u:Color N,density a b c u X ∂AdS5CFT4.Protected.Gaussian.ensemble (Label N)

theorem chart_L1(N:ℕ)(a b c:Bool):
    Integrable (fun X=>∑u:Color N,density a b c u X) (AdS5CFT4.Protected.Gaussian.ensemble (Label N)):=by
  exact integrable_finsetSum _ (fun u _=>actual_L1 (plus c u) (minus a b u))

theorem measured_chart(N:ℕ)(a b c:Bool):
    chart N a b c=∑ij:Bool×Bool,(N:ℂ)^(cycles (loop a b c (pairPerm ij.1 ij.2))):=by
  unfold chart density
  rw [integral_finsetSum _ (fun u _=>actual_L1 (plus c u) (minus a b u))]
  simp_rw [actual_sewing,sew_four,Nat.cast_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro ij hij
  have E(u:Color N):((if consistent (loop a b c (pairPerm ij.1 ij.2)) u then (1:ℕ) else 0):ℂ)=
    if consistent (loop a b c (pairPerm ij.1 ij.2)) u then 1 else 0:=by split_ifs <;>norm_num
  have G:=congrArg (fun n:ℕ=>(n:ℂ)) (coloring_count N (loop a b c (pairPerm ij.1 ij.2)))
  push_cast at G
  convert G using 1 <;>try simp
#print axioms actual_sewing_iff
#print axioms measured_chart
end AdS5CFT4.Perturbative.Bethe334
