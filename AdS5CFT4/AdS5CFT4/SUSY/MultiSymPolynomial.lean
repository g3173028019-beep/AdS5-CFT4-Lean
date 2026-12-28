import AdS5CFT4.SUSY.MultiSymOccupancy
import Mathlib.Algebra.MvPolynomial.Rename

/-! Genuine multivariate polynomial ring in the 3N diagonal
complex scalar coordinates. A fixed multidegree slice consists
of exactly the literal monomials indexed by Allocation. Weyl
permutation acts by actual variable rename, not an assumed
permutation on an unrelated finite toy state space. -/
noncomputable section
open BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.MultiSym

abbrev Var(N:ℕ):Type:=Fin N×Fin 3
abbrev Poly(N:ℕ):Type:=MvPolynomial (Var N) ℂ

def exponent{N:ℕ}{m:Grade}(a:Allocation N m):Var N→₀ℕ:=
 Finsupp.equivFunOnFinite.symm (fun p=>(a.val p.1 p.2).val)
lemma exponent_entry{N:ℕ}{m:Grade}(a:Allocation N m)(i:Fin N)(j:Fin 3):
 exponent a (i,j)=(a.val i j).val:=rfl
theorem exponent_inj{N:ℕ}{m:Grade}:Function.Injective (exponent (N:=N) (m:=m)):=by
 intro a b H
 apply Subtype.ext;funext i j;apply Fin.ext
 exact congrArg (fun e:Var N→₀ℕ=>e (i,j)) H
def degreeOK{N:ℕ}(m:Grade)(e:Var N→₀ℕ):Prop:=∀j:Fin 3,(∑i:Fin N,e (i,j))=m j
lemma exponent_degree{N:ℕ}{m:Grade}(a:Allocation N m):degreeOK m (exponent a):=a.property
def unpack{N:ℕ}{m:Grade}(e:Var N→₀ℕ)(h:degreeOK m e):Allocation N m where
 val i j:=⟨e (i,j),Nat.lt_succ_of_le (by
  have H:e (i,j)≤∑k:Fin N,e (k,j):=Finset.single_le_sum (f:=fun k:Fin N=>e (k,j)) (fun i hi=>Nat.zero_le _) (Finset.mem_univ i)
  rw [h j] at H
  exact H)⟩
 property:=h
theorem unpack_exp{N:ℕ}{m:Grade}(e:Var N→₀ℕ)(h:degreeOK m e):exponent (unpack e h)=e:=by ext p;rcases p with ⟨i,j⟩;rfl

def varPerm{N:ℕ}(σ:Equiv.Perm (Fin N)):Var N≃Var N:=Equiv.prodCongr σ.symm (Equiv.refl (Fin 3))
theorem permute_exponent{N:ℕ}{m:Grade}(σ:Equiv.Perm (Fin N))(f:Allocation N m):
 (exponent f).mapDomain (varPerm σ)=exponent (permute σ f):=by
 rw [←Finsupp.equivMapDomain_eq_mapDomain]
 ext p
 rw [Finsupp.equivMapDomain_apply]
 rfl
theorem rename_coeff{N:ℕ}{m:Grade}(σ:Equiv.Perm (Fin N))(f:Allocation N m)(p:Poly N):
 (rename (varPerm σ) p).coeff (exponent (permute σ f))=p.coeff (exponent f):=by
 rw [←permute_exponent,MvPolynomial.coeff_rename_mapDomain _ (varPerm σ).injective]
def permEquiv{N:ℕ}{m:Grade}(σ:Equiv.Perm (Fin N)):Allocation N m≃Allocation N m where
 toFun:=permute σ
 invFun:=permute σ.symm
 left_inv a:=by apply Subtype.ext;funext i;change a.val (σ (σ.symm i))=a.val i;rw [Equiv.apply_symm_apply]
 right_inv a:=by apply Subtype.ext;funext i;change a.val (σ.symm (σ i))=a.val i;rw [Equiv.symm_apply_apply]

def polynomial{N:ℕ}{m:Grade}(c:Allocation N m→ℂ):Poly N:=
 ∑a:Allocation N m,monomial (exponent a) (c a)
def readCoeff{N:ℕ}{m:Grade}(p:Poly N)(a:Allocation N m):ℂ:=p.coeff (exponent a)
theorem read_polynomial{N:ℕ}{m:Grade}(c:Allocation N m→ℂ)(a:Allocation N m):
 readCoeff (polynomial c) a=c a:=by
 classical
 unfold readCoeff polynomial
 rw [MvPolynomial.coeff_sum]
 simp [exponent_inj.eq_iff]
def HasGrade{N:ℕ}(m:Grade)(p:Poly N):Prop:=∀e:Var N→₀ℕ,¬degreeOK m e→p.coeff e=0
def WeylInvariant{N:ℕ}(p:Poly N):Prop:=∀σ:Equiv.Perm (Fin N),rename (varPerm σ) p=p
lemma polynomial_grade{N:ℕ}{m:Grade}(c:Allocation N m→ℂ):HasGrade m (polynomial c):=by
 classical
 intro e h
 have E(a:Allocation N m):e≠exponent a:=by
  intro H
  exact h (H.symm ▸ exponent_degree a)
 unfold polynomial
 classical
 rw [MvPolynomial.coeff_sum]
 simp [E]
theorem polynomial_read{N:ℕ}{m:Grade}(p:Poly N)(h:HasGrade m p):
 polynomial (readCoeff (m:=m) p)=p:=by
 classical
 ext e
 by_cases E:degreeOK m e
 · have H:=read_polynomial (readCoeff (m:=m) p) (unpack e E)
   simpa [readCoeff,unpack_exp] using H
 · rw [polynomial_grade (readCoeff (m:=m) p) e E,h e E]
theorem invariant_read{N:ℕ}{m:Grade}(p:Poly N)(h:WeylInvariant p)(σ:Equiv.Perm (Fin N))(a:Allocation N m):
 readCoeff p (permute σ a)=readCoeff p a:=by
 unfold readCoeff
 have E:=rename_coeff σ a p
 rwa [h σ] at E
theorem polynomial_invariant{N:ℕ}{m:Grade}(c:Allocation N m→ℂ)
 (h:∀σ:Equiv.Perm (Fin N),∀a,c (permute σ a)=c a):WeylInvariant (polynomial c):=by
 classical
 intro σ
 unfold polynomial
 rw [map_sum]
 simp_rw [rename_monomial,permute_exponent]
 have E:=Equiv.sum_comp (permEquiv (m:=m) σ) (fun a=>monomial (exponent a) (c a):Allocation N m→Poly N)
 change (∑a:Allocation N m,monomial (exponent (permute σ a)) (c (permute σ a)))=_ at E
 simpa only [h σ] using E
#print axioms unpack_exp
#print axioms rename_coeff
#print axioms read_polynomial
#print axioms polynomial_read
#print axioms polynomial_invariant
end AdS5CFT4.SUSY.MultiSym
