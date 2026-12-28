import AdS5CFT4.Localization.JointHermiteTriplePerm
import AdS5CFT4.Localization.JointHermiteRows
/-! Arbitrary genuine three-coordinate tests in the true squared
Hermite Slater measure. Integrating every unmarked row produces its
actual orthogonality factor; the surviving three-mark permutations
have the true determinant sign. -/
noncomputable section
open MeasureTheory ProbabilityTheory Finset Matrix
namespace AdS5CFT4.Localization.JointHermite3
open JointHermite

def coords(p:tripleR):Fin 3→ℝ:=![p.1.1,p.1.2,p.2]

def testProd{N:ℕ}(a b:Fin 3→Fin N)(p:tripleR):ℝ:=
  ∏i:Fin 3,orbitalPair (a i) (b i) (coords p i)

def tripleAdmissible(N:ℕ)(g:tripleR→ℝ):Prop:=
  ∀a b:Fin 3→Fin N,Integrable (fun p↦g p*testProd a b p) tripleMeasure

def tripleGram{N:ℕ}(g:tripleR→ℝ)(a b:Fin 3→Fin N):ℝ:=
  ∫p,g p*testProd a b p ∂tripleMeasure

theorem markedProd_eq{N:ℕ}(f:Fin 3↪Fin N)(p q:Equiv.Perm (Fin N))(x:tripleR):
    markedProduct (fun i z↦orbitalPair (p i) (q i) z) f x=testProd (p∘f) (q∘f) x:=by
  unfold markedProduct testProd
  rw [Fin.prod_univ_three]
  rfl

def sector3{N:ℕ}(g:tripleR→ℝ)(j k l:Fin N)(p q:Equiv.Perm (Fin N))(x:cartan N):ℝ:=
  eps p*eps q*(g ((x j,x k),x l)*(∏i,orbitalPair (p i) (q i) (x i)))

theorem sector3_int(n:ℕ)(g:tripleR→ℝ)(G:tripleAdmissible (n+3) g)
    (j:Fin (n+3))(k:Fin (n+2))(l:Fin (n+1))(p q:Equiv.Perm (Fin (n+3))):
    Integrable (sector3 g j (mark2 j k) (mark3 j k l) p q) (gaussianCartan (n+3)):=by
  unfold sector3
  apply Integrable.const_mul
  have H:Integrable (fun x:tripleR↦g x*markedProduct (fun i z↦orbitalPair (p i) (q i) z)
      (marks j k l) x) tripleMeasure:=by
    simp_rw [markedProd_eq]
    exact G _ _
  exact joined3_integrable n j k l g (fun i z↦orbitalPair (p i) (q i) z) H (fun i↦orbital_integrable _ _)

def row3(n:ℕ)(g:tripleR→ℝ)(j:Fin (n+3))(k:Fin (n+2))(l:Fin (n+1))(p q:Equiv.Perm (Fin (n+3))):ℝ:=
  eps p*eps q*tripleGram g (p∘marks j k l) (q∘marks j k l)*
    ∏i:Fin n,(if p (rest j k l i)=q (rest j k l i) then 1 else 0)

theorem sector3_integral(n:ℕ)(g:tripleR→ℝ)(j:Fin (n+3))(k:Fin (n+2))(l:Fin (n+1))
    (p q:Equiv.Perm (Fin (n+3))):
    (∫x,sector3 g j (mark2 j k) (mark3 j k l) p q x ∂gaussianCartan (n+3))=row3 n g j k l p q:=by
  unfold sector3 row3 tripleGram
  rw [integral_const_mul]
  change eps p*eps q*(∫x:cartan (n+3),g (marked j k l x)*∏i,orbitalPair (p i) (q i) (x i)
      ∂gaussianCartan (n+3))=_
  rw [joined3_integral]
  simp_rw [markedProd_eq,orbital_integral]
  ring

def exchange3{N:ℕ}(g:tripleR→ℝ)(a:Fin 3→Fin N):ℝ:=
  ∑σ:Equiv.Perm (Fin 3),eps σ*tripleGram g a (a∘σ)

theorem row3_vanish(n:ℕ)(g:tripleR→ℝ)(j:Fin (n+3))(k:Fin (n+2))(l:Fin (n+1))(p q:Equiv.Perm (Fin (n+3)))
    (H:∀σ:Equiv.Perm (Fin 3),q≠partner (marks j k l) p σ):row3 n g j k l p q=0:=by
  have E:∃i:Fin (n+3),i∉Set.range (marks j k l)∧q i≠p i:=by
    by_contra! F
    obtain ⟨σ,P⟩:=partner_surj_on (marks j k l) p q F
    exact H σ P
  obtain ⟨i,I,J⟩:=E
  obtain ⟨r,R⟩:=rest_cover3 j k l I
  unfold row3
  rw [prod_eq_zero (mem_univ r) (by rw [R,if_neg (Ne.symm J)]),mul_zero]

theorem row3_partner(n:ℕ)(g:tripleR→ℝ)(j:Fin (n+3))(k:Fin (n+2))(l:Fin (n+1))
    (p:Equiv.Perm (Fin (n+3)))(σ:Equiv.Perm (Fin 3)):
    row3 n g j k l p (partner (marks j k l) p σ)=
      eps σ*tripleGram g (p∘marks j k l) ((p∘marks j k l)∘σ):=by
  unfold row3
  rw [partner_eps]
  have E:(fun i:Fin 3↦(partner (marks j k l) p σ) (marks j k l i))=
      ((p∘marks j k l)∘σ):=funext (fun i↦partner_apply _ _ _ _)
  change eps σ*tripleGram g (p∘marks j k l) (fun i:Fin 3↦(partner (marks j k l) p σ) (marks j k l i))*_ = _
  rw [E]
  simp only [partner_outside _ _ _ _ (rest_outside j k l _),↓reduceIte,prod_const_one,mul_one]

theorem row3_sum(n:ℕ)(g:tripleR→ℝ)(j:Fin (n+3))(k:Fin (n+2))(l:Fin (n+1))(p:Equiv.Perm (Fin (n+3))):
    (∑q:Equiv.Perm (Fin (n+3)),row3 n g j k l p q)=exchange3 g (p∘marks j k l):=by
  classical
  rw [←sum_subset (s₁:=(univ:Finset (Equiv.Perm (Fin 3))).image (partner (marks j k l) p))
    (s₂:=univ) (subset_univ _) (by
      intro q _ H
      apply row3_vanish
      intro σ E
      exact H (mem_image.mpr ⟨σ,mem_univ _,E.symm⟩)),
    sum_image (fun _ _ _ _ E↦partner_inj _ _ E)]
  unfold exchange3
  exact sum_congr rfl (fun σ _↦row3_partner n g j k l p σ)

#print axioms row3_sum
end AdS5CFT4.Localization.JointHermite3
