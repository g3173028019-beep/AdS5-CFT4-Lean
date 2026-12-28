import AdS5CFT4.Localization.OrientifoldCartanSectors
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
/-! # Genuine B/C/D finite-rank Weyl-invariant polynomial basis
Permutation invariance is actual MvPolynomial rename. After
the proved sign-sector decomposition, injectivity and parity
uniqueness force each underlying square-variable polynomial
to be symmetric. Mathlib's constructive fundamental theorem
of symmetric polynomials then gives independent e_i generators.
D has the independent second, Pfaffian-odd sector, not the same
ring as B/C. Full adjoint-invariant/Cartan restriction and the
protected half-BPS identification remain stated inputs.
-/
noncomputable section
open MvPolynomial Finset
namespace AdS5CFT4.Localization.OrientifoldCartan

theorem rename_square {n:ℕ}(e:Equiv.Perm (Fin n))(p:P n):
    rename e (squareMap n p)=squareMap n (rename e p):=by
  have H:(rename e).comp (squareMap n)=(squareMap n).comp (rename e):=by
    apply algHom_ext
    intro i
    simp [squareMap,map_pow]
  exact congrArg (fun f:P n→ₐ[ℂ]P n↦f p) H
theorem rename_mask{n:ℕ}(e:Equiv.Perm (Fin n))(b:Fin 2):
    Finsupp.mapDomain e (b.val • ones n)=b.val • ones n:=by
  ext i
  rw [Finsupp.mapDomain_equiv_apply]
  simp
theorem rename_sector{n:ℕ}(e:Equiv.Perm (Fin n))(b:Fin 2)(p:P n):
    rename e (sector b p)=sector b (rename e p):=by
  unfold sector
  rw [map_mul,rename_monomial,rename_mask,rename_square]

theorem actual_sector_support{n:ℕ}(b:Fin 2)(p:P n)(d:Exp n)(H:cf d (sector b p)≠0):
    inSector b d:=by
  have J:∃e:Exp n,d=lift b e:=by
    by_contra K
    apply H
    rw [p.as_sum,sector_sum,cf_sum]
    apply sum_eq_zero
    intro e _
    rw [sector_monomial,cf_monomial]
    exact if_neg (fun E↦K ⟨e,E⟩)
  obtain ⟨e,rfl⟩:=J
  intro i
  rw [lift_apply]
  omega

def symGen(n:ℕ):P n→ₐ[ℂ]P n:=aeval (fun i↦esymm (Fin n) ℂ (i.val+1))
theorem genSymmetric(n:ℕ)(p:P n):(symGen n p).IsSymmetric:=by
  rw [symGen,←esymmAlgHom_apply]
  exact (esymmAlgHom (Fin n) ℂ n p).property
theorem genInjective(n:ℕ):Function.Injective (symGen n):=by
  intro p q H
  apply (esymmAlgEquiv (Fin n) ℂ (n:=n) (by simp)).injective
  apply Subtype.ext
  change (esymmAlgHom (Fin n) ℂ n p).val=(esymmAlgHom (Fin n) ℂ n q).val
  rw [esymmAlgHom_apply,esymmAlgHom_apply]
  exact H
theorem genSurjective{n:ℕ}(p:P n)(H:p.IsSymmetric):∃q:P n,symGen n q=p:=by
  let E:=esymmAlgEquiv (Fin n) ℂ (n:=n) (by simp)
  refine ⟨E.symm ⟨p,H⟩,?_⟩
  rw [symGen,←esymmAlgHom_apply]
  exact congrArg Subtype.val (E.apply_symm_apply ⟨p,H⟩)

def BC{n:ℕ}(p:P n):Prop:=(∀s:Finset (Fin n),flip s p=p)∧p.IsSymmetric
def D{n:ℕ}(p:P n):Prop:=(∀i j:Fin n,i≠j→flip {i,j} p=p)∧p.IsSymmetric
def BCgen(n:ℕ)(p:P n):P n:=sector 0 (symGen n p)
def Dgen(n:ℕ)(p q:P n):P n:=sector 0 (symGen n p)+sector 1 (symGen n q)

theorem BCgen_mem(n:ℕ)(p:P n):BC (BCgen n p):=by
  unfold BC BCgen
  constructor
  · apply (full_signs_iff _).mpr
    intro d D i
    have E:=actual_sector_support 0 (symGen n p) d D i
    exact Nat.even_iff.mpr (show d i%2=0 from E)
  · intro e
    rw [rename_sector,genSymmetric n p e]
theorem Dgen_mem(n:ℕ)(p q:P n):D (Dgen n p q):=by
  unfold D Dgen
  constructor
  · apply (pair_signs_iff _).mpr
    intro d H i j
    rw [cf_add] at H
    by_cases Z:cf d (sector 0 (symGen n p))=0
    · rw [Z,zero_add] at H
      exact (actual_sector_support 1 _ d H i).trans (actual_sector_support 1 _ d H j).symm
    · exact (actual_sector_support 0 _ d Z i).trans (actual_sector_support 0 _ d Z j).symm
  · intro e
    rw [map_add,rename_sector,rename_sector,genSymmetric n p e,genSymmetric n q e]

theorem BC_basis {n:ℕ}(p:P n):BC p↔∃!q:P n,BCgen n q=p:=by
  constructor
  · rintro ⟨H,J⟩
    have V:=full_sign_rep p H
    have S:(extracted 0 p).IsSymmetric:=by
      intro e
      have E:=congrArg (rename e) V
      rw [J e,rename_sector] at E
      exact sector_injective 0 (E.symm.trans V)
    obtain ⟨f,F⟩:=genSurjective _ S
    refine ⟨f,?_ ,?_⟩
    · change sector 0 (symGen n f)=p
      rw [F,←V]
    · intro q Q
      apply genInjective
      apply sector_injective 0
      unfold BCgen at Q
      rwa [F,←V]
  · rintro ⟨q,h,_⟩
    rw [←h]
    exact BCgen_mem n q

theorem D_basis {n:ℕ}(N:0 < n)(p:P n):D p↔∃!q:P n×P n,Dgen n q.1 q.2=p:=by
  constructor
  · rintro ⟨H,J⟩
    have V:=pair_sign_rep N p H
    have S:∀e:Equiv.Perm (Fin n),
        rename e (extracted 0 p)=extracted 0 p ∧ rename e (extracted 1 p)=extracted 1 p:=by
      intro e
      have E:=congrArg (rename e) V
      rw [J e,map_add,rename_sector,rename_sector] at E
      exact sectors_unique N _ _ _ _ (E.symm.trans V)
    obtain ⟨f,F⟩:=genSurjective _ (fun e↦(S e).1)
    obtain ⟨g,G⟩:=genSurjective _ (fun e↦(S e).2)
    refine ⟨(f,g),?_ ,?_⟩
    · change sector 0 (symGen n f)+sector 1 (symGen n g)=p
      rw [F,G,←V]
    · rintro ⟨q,r⟩ E
      unfold Dgen at E
      dsimp only at E
      have Z:=sectors_unique N _ _ _ _ (E.trans V)
      apply Prod.ext
      · exact genInjective n (Z.1.trans F.symm)
      · exact genInjective n (Z.2.trans G.symm)
  · rintro ⟨⟨q,r⟩,h,_⟩
    rw [←h]
    exact Dgen_mem n q r
#print axioms BC_basis
#print axioms D_basis
end AdS5CFT4.Localization.OrientifoldCartan
