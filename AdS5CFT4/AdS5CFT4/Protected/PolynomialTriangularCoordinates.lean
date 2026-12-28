import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Tactic

/-! Finite triangular polynomial coordinate changes. Surjectivity
is proved by adjoining each next variable from strictly lower
ones. Injectivity uses the genuine ACC on kernels of iterates of
a surjective endomorphism of a Noetherian ring; this does not
assume that arbitrary surjective endomorphisms are injective. -/
noncomputable section
namespace AdS5CFT4.Protected.PolynomialTriangular
open MvPolynomial
open scoped Classical

abbrev Poly(r:ℕ):=MvPolynomial (Fin r) ℂ

def lowPoly(r k:ℕ):Subalgebra ℂ (Poly r):=Algebra.adjoin ℂ {f | ∃i:Fin r,i.val<k ∧ f=X i}

lemma lower_X(r k:ℕ)(i:Fin r)(h:i.val<k):X i∈lowPoly r k:=
 Algebra.subset_adjoin ⟨i,h,rfl⟩

lemma lower_mono(r:ℕ){j k:ℕ}(h:j≤k):lowPoly r j≤lowPoly r k:=by
 apply Algebra.adjoin_mono
 rintro x ⟨i,hi,rfl⟩
 exact ⟨i,lt_of_lt_of_le hi h,rfl⟩

theorem triangular_surj(r:ℕ)(f:Fin r→Poly r)(c:Fin r→ℂ)
 (hn:∀i,c i≠0)(ht:∀i,f i-C (c i)*X i∈lowPoly r i.val):
 Function.Surjective (aeval f : Poly r→ₐ[ℂ] Poly r):=by
 let φ:Poly r→ₐ[ℂ]Poly r:=aeval f
 have H(i:Fin r):X i∈φ.range:=by
  obtain ⟨k,hk⟩:=show ∃k:ℕ,i.val=k from ⟨i.val,rfl⟩
  induction k using Nat.strong_induction_on generalizing i with
  | ind k IH=>
   have M:lowPoly r i.val≤φ.range:=by
    apply Algebra.adjoin_le
    rintro x ⟨j,hj,rfl⟩
    exact IH j.val (by omega) j rfl
   have F:f i∈φ.range:=⟨X i,by simp [φ]⟩
   have L:=M (ht i)
   have E: C (c i)*X i∈φ.range:=by
    convert φ.range.sub_mem F L using 1
    ring
   have E':c i • (X i:Poly r)∈φ.range:=by simpa only [smul_eq_C_mul] using E
   have Z:=φ.range.smul_mem E' (c i)⁻¹
   rw [smul_smul,inv_mul_cancel₀ (hn i),one_smul] at Z
   exact Z
 have K:Algebra.adjoin ℂ (Set.range (X:Fin r→Poly r))≤φ.range:=Algebra.adjoin_le (by rintro x ⟨i,rfl⟩;exact H i)
 rw [adjoin_range_X] at K
 intro p
 exact K (by trivial: p∈(⊤:Subalgebra ℂ (Poly r)))

def endIter{R:Type*}[CommRing R](f:R→+*R):ℕ→R→+*R
 | 0=>RingHom.id R
 | k+1=>f.comp (endIter f k)

lemma endIter_surj{R:Type*}[CommRing R](f:R→+*R)(hf:Function.Surjective f)(k:ℕ):
 Function.Surjective (endIter f k):=by
 induction k with
 | zero=>exact Function.surjective_id
 | succ k IH=>exact hf.comp IH

theorem noetherian_endo_injective{R:Type*}[CommRing R][IsNoetherianRing R](f:R→+*R)
 (hf:Function.Surjective f):Function.Injective f:=by
 let K:ℕ→o Submodule R R:=⟨fun n=>RingHom.ker (endIter f n),monotone_nat_of_le_succ (by
  intro n x hx
  change endIter f (n+1) x=0
  change endIter f n x=0 at hx
  change f (endIter f n x)=0
  rw [hx,map_zero])⟩
 obtain ⟨n,hn⟩:∃n,∀m,n≤m→K n=K m:=
  (monotone_stabilizes_iff_noetherian.mpr (inferInstance:IsNoetherian R R)) K
 intro a b hab
 obtain ⟨y,hy⟩:=endIter_surj f hf n (a-b)
 have H:y∈K (n+1):=by
  change f (endIter f n y)=0
  rw [hy,map_sub,hab,sub_self]
 rw [←hn (n+1) (Nat.le_succ n)] at H
 change endIter f n y=0 at H
 exact sub_eq_zero.mp (hy.symm.trans H)

theorem triangular_bijective(r:ℕ)(f:Fin r→Poly r)(c:Fin r→ℂ)
 (hn:∀i,c i≠0)(ht:∀i,f i-C (c i)*X i∈lowPoly r i.val):
 Function.Bijective (aeval f : Poly r→ₐ[ℂ] Poly r):=
 ⟨noetherian_endo_injective (aeval f).toRingHom (triangular_surj r f c hn ht),triangular_surj r f c hn ht⟩

#print axioms triangular_surj
#print axioms noetherian_endo_injective
#print axioms triangular_bijective
end AdS5CFT4.Protected.PolynomialTriangular
