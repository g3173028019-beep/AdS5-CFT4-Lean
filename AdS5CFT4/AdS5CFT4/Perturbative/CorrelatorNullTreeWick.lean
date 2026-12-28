import AdS5CFT4.Perturbative.QuarticAdjointBasis
import Mathlib.Data.Fintype.Perm

/-! Original alternating four bilinear hypermultiplet component:
O_0,O_2=Tr(q^+)², O_1,O_3=Tr(tilde q^+)².
Each actual trace basis is normalized Tr(T^a T^b)=δ_ab/2,
and the only nonzero covariances connect opposite polarities.
Connected Born contractions are the four-edge cycles, not the
disconnected two-point squares. Each labelled pairing is counted once.
-/
namespace AdS5CFT4.Perturbative.CorrelatorNull
open Finset Matrix
open scoped BigOperators
variable {d:ℕ}

def bit(i:Fin 4):Bool:= @decide ((2 : ℕ) ≤ i.val) _
def hv(i:Fin 4):Fin 4:=if bit i then 2 else 0
def av(i:Fin 4):Fin 4:=if bit i then 3 else 1
def edge(p:Equiv.Perm (Fin 4))(i:Fin 4):Bool×Bool:=(bit i,bit (p i))

/-- Both outgoing labelled fields at vertex 0 end at different
antiholomorphic vertices. By bijectivity of the actual Wick matching,
this is exactly a connected four-cycle. -/
def cyc(p:Equiv.Perm (Fin 4)):Prop:=bit (p 0)≠bit (p 1)
instance (p:Equiv.Perm (Fin 4)):Decidable (cyc p):=inferInstanceAs
  (Decidable (bit (p 0)≠bit (p 1)))

theorem cycle_bijective(p:Equiv.Perm (Fin 4))(h:cyc p):
    Function.Bijective (edge p):=
  (show ∀p:Equiv.Perm (Fin 4),cyc p→Function.Bijective (edge p) by decide) p h

theorem connected_count:(univ.filter cyc).card=16:=by decide

/-- Verify that not counted contractions are precisely the two possible
disconnected doubled edges. No mixed graph can have a third component. -/
theorem discarded_doubles(p:Equiv.Perm (Fin 4))(h:¬cyc p):
    (∀i,bit (p i)=bit i)∨(∀i,bit (p i)=!(bit i)):=
  (show ∀p:Equiv.Perm (Fin 4),¬cyc p→
      (∀i,bit (p i)=bit i)∨(∀i,bit (p i)=!(bit i)) by decide) p h

def compatible(p:Equiv.Perm (Fin 4))(c:Fin 4→Fin d):Prop:=
    ∀i,c (hv i)=c (av (p i))
instance (p:Equiv.Perm (Fin 4))(c:Fin 4→Fin d):Decidable (compatible p c):=
  inferInstanceAs (Decidable (∀i,c (hv i)=c (av (p i))))

theorem endpoint_coverage(p:Equiv.Perm (Fin 4))(h:cyc p):
    (∃i,hv i=0∧av (p i)=1)∧
    (∃i,hv i=0∧av (p i)=3)∧
    (∃i,hv i=2∧av (p i)=1)∧
    (∃i,hv i=2∧av (p i)=3):=
  (show ∀p:Equiv.Perm (Fin 4),cyc p→
    (∃i,hv i=0∧av (p i)=1)∧
    (∃i,hv i=0∧av (p i)=3)∧
    (∃i,hv i=2∧av (p i)=1)∧
    (∃i,hv i=2∧av (p i)=3) by decide) p h

theorem color_connected(p:Equiv.Perm (Fin 4))(h:cyc p)(c:Fin 4→Fin d):
    compatible p c↔∀j,c j=c 0:=by
  constructor
  · intro C
    obtain ⟨⟨i,hi,h'i⟩,⟨j,hj,h'j⟩,⟨k,hk,h'k⟩,⟨l,hl,h'l⟩⟩:=endpoint_coverage p h
    have E:=C i; rw [hi,h'i] at E
    have F:=C j; rw [hj,h'j] at F
    have G:=C k; rw [hk,h'k] at G
    intro v
    fin_cases v
    · rfl
    · exact E.symm
    · exact G.trans E.symm
    · exact F.symm
  · intro C i
    exact (C _).trans (C _).symm

def colorEquiv(p:Equiv.Perm (Fin 4))(h:cyc p):
    {c:Fin 4→Fin d // compatible p c} ≃ Fin d where
  toFun c:=c.val 0
  invFun a:=⟨fun _=>a,by intro i;rfl⟩
  left_inv c:=by
    apply Subtype.ext
    funext i
    exact ((color_connected p h c.val).mp c.property i).symm
  right_inv a:=rfl

theorem color_count(p:Equiv.Perm (Fin 4))(h:cyc p):
    ((univ.filter (compatible (d:=d) p)).card)=d:=by
  rw [←Fintype.card_subtype (compatible (d:=d) p),Fintype.card_congr (colorEquiv p h)]
  simp

noncomputable def covarianceWeight(A:Bool×Bool→ℂ)(p:Equiv.Perm (Fin 4))
    (c:Fin 4→Fin d):ℂ:=
  ∏i:Fin 4,if c (hv i)=c (av (p i)) then A (edge p i) else 0

theorem measured_covariance(A:Bool×Bool→ℂ)(p:Equiv.Perm (Fin 4))
    (h:cyc p)(c:Fin 4→Fin d):
    covarianceWeight A p c=if compatible p c then ∏e:Bool×Bool,A e else 0:=by
  classical
  by_cases C:compatible p c
  · rw [if_pos C]
    unfold covarianceWeight
    simp_rw [if_pos (C _)]
    exact Fintype.prod_equiv (Equiv.ofBijective (edge p) (cycle_bijective p h)) _ _ (fun _=>rfl)
  · rw [if_neg C]
    obtain ⟨i,hi⟩:∃i,c (hv i)≠c (av (p i)):=by
      simpa [compatible,not_forall] using C
    apply Finset.prod_eq_zero (mem_univ i)
    exact if_neg hi

noncomputable def born(A:Bool×Bool→ℂ)(d:ℕ):ℂ:=
    (1/2)^4 * ∑p∈univ.filter cyc,∑c:Fin 4→Fin d,covarianceWeight A p c

theorem connected_born(A:Bool×Bool→ℂ)(d:ℕ):
    born A d=(d:ℂ)*(∏e:Bool×Bool,A e):=by
  unfold born
  have E (p:Equiv.Perm (Fin 4))(P:p∈univ.filter cyc):
      (∑c:Fin 4→Fin d,covarianceWeight A p c)=(d:ℂ)*(∏e:Bool×Bool,A e):=by
    simp_rw [measured_covariance A p (mem_filter.mp P).2]
    rw [←sum_filter,sum_const,color_count p (mem_filter.mp P).2,nsmul_eq_mul]
  rw [sum_congr rfl E,sum_const,connected_count]
  norm_num <;> ring

/-- Each trace-normalized bilinear really contributes the factor 1/2. -/
theorem original_bilinear {N:ℕ}(B:QuarticAdjoint.TraceBasis N (Fin d))(f:Fin d→ℂ):
    ((∑a,f a • B.T a)*(∑a,f a • B.T a)).trace=(1/2)*∑a,(f a)^2:=by
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,B.orthogonal]
  rw [mul_sum]
  apply sum_congr rfl;intro i _
  simp [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.sum_ite_eq']
  ring

#print axioms connected_born
#print axioms original_bilinear
end AdS5CFT4.Perturbative.CorrelatorNull
