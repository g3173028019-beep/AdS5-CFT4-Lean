import AdS5CFT4.Localization.OrientifoldCartanSigns
/-! # Exact parity-sector basis via actual square substitution
The even sector is literally Q(x₁²,...,xₙ²) and the odd sector
is (∏x_i)Q(x₁²,...,xₙ²). Coefficient extraction from actual
MvPolynomial proves injectivity and the two-sector direct sum;
no Hilbert counting assertion is needed for this step.
-/
noncomputable section
open MvPolynomial Finset
namespace AdS5CFT4.Localization.OrientifoldCartan

def ones(n:ℕ):Exp n:=Finsupp.equivFunOnFinite.symm (fun _:Fin n↦1)
def squareMap(n:ℕ):P n→ₐ[ℂ]P n:=aeval (fun i↦X i^2)
def lift {n:ℕ}(b:Fin 2)(d:Exp n):Exp n:=2 • d+b.val • ones n
def half {n:ℕ}(d:Exp n):Exp n:=d.mapRange (fun x↦x/2) (by norm_num)
def pf(n:ℕ):P n:=monomial (ones n) 1
def sector {n:ℕ}(b:Fin 2)(p:P n):P n:=monomial (b.val • ones n) 1*squareMap n p

@[simp] theorem ones_apply(n:ℕ)(i:Fin n):ones n i=1:=by simp [ones]
@[simp] theorem lift_apply{n:ℕ}(b:Fin 2)(d:Exp n)(i:Fin n):
    lift b d i=2*d i+b.val:=by simp [lift,nsmul_eq_mul]
@[simp] theorem half_apply{n:ℕ}(d:Exp n)(i:Fin n):half d i=d i/2:=rfl
theorem lift_inj{n:ℕ}(b:Fin 2):Function.Injective (lift (n:=n) b):=by
  intro d e H
  ext i
  have J:=congrArg (fun x:Exp n↦x i) H
  simp at J
  omega
theorem lift_half {n:ℕ}(b:Fin 2)(d:Exp n)(H:∀i,d i%2=b.val):lift b (half d)=d:=by
  ext i
  simp only [lift_apply,half_apply]
  have J:=H i
  omega
theorem lift_disjoint{n:ℕ}(N:0 < n){b c:Fin 2}(J:b≠c)(d e:Exp n):
    lift b d≠lift c e:=by
  intro H
  have K:=congrArg (fun x:Exp n↦x ⟨0,N⟩) H
  simp only [lift_apply] at K
  apply J
  apply Fin.ext
  omega

theorem square_monomial{n:ℕ}(d:Exp n)(a:ℂ):
    squareMap n (monomial d a)=monomial (2•d) a:=by
  rw [squareMap,aeval_monomial,monomial_eq]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _↦pow_zero _),
    Finsupp.prod_fintype _ _ (fun _↦pow_zero _)]
  apply prod_congr rfl
  intro i _
  rw [←pow_mul]
  simp [nsmul_eq_mul]
theorem sector_monomial{n:ℕ}(b:Fin 2)(d:Exp n)(a:ℂ):
    sector b (monomial d a)=monomial (lift b d) a:=by
  unfold sector lift
  rw [square_monomial,monomial_mul,one_mul,add_comm]
theorem sector_sum{n:ℕ}{ι:Type*}(b:Fin 2)(s:Finset ι)(f:ι→P n):
    sector b (∑i∈s,f i)=∑i∈s,sector b (f i):=by
  unfold sector
  rw [map_sum,mul_sum]
theorem sector_add{n:ℕ}(b:Fin 2)(p q:P n):
    sector b (p+q)=sector b p+sector b q:=by unfold sector;rw [map_add,mul_add]
theorem sector0{n:ℕ}(p:P n):sector 0 p=squareMap n p:=by simp [sector]
theorem sector1{n:ℕ}(p:P n):sector 1 p=pf n*squareMap n p:=by simp [sector,pf]
theorem coefficient_sector{n:ℕ}(b:Fin 2)(p:P n)(d:Exp n):
    cf (lift b d) (sector b p)=cf d p:=by
  classical
  conv_lhs => rw [p.as_sum]
  rw [sector_sum,cf_sum]
  simp_rw [sector_monomial,cf_monomial]
  by_cases H:d∈p.support
  · rw [sum_eq_single d]
    · simp
    · intro e E N
      have D:lift b d≠lift b e:=fun J↦N ((lift_inj b J).symm)
      simp [D]
    · exact fun K↦False.elim (K H)
  · rw [show cf d p=0 from notMem_support_iff.mp H]
    apply sum_eq_zero
    intro e E
    have D:lift b d≠lift b e:=fun K↦H (lift_inj b K ▸ E)
    simp [D]
theorem sector_injective{n:ℕ}(b:Fin 2):Function.Injective (sector (n:=n) b):=by
  intro p q H
  ext d
  change cf d p=cf d q
  rw [←coefficient_sector b p d,←coefficient_sector b q d,H]
theorem coefficient_other{n:ℕ}(N:0 < n){b c:Fin 2}(C:b≠c)(p:P n)(d:Exp n):
    cf (lift b d) (sector c p)=0:=by
  classical
  rw [p.as_sum,sector_sum,cf_sum]
  apply sum_eq_zero
  intro e _
  rw [sector_monomial,cf_monomial]
  exact if_neg (lift_disjoint N C _ _)
theorem sectors_unique{n:ℕ}(N:0 < n)(p q r s:P n)
    (H:sector 0 p+sector 1 q=sector 0 r+sector 1 s):p=r∧q=s:=by
  constructor <;> ext d
  · change cf d p=cf d r
    have J:=congrArg (cf (lift 0 d)) H
    simp only [cf_add,coefficient_sector,coefficient_other N (by decide : (0:Fin 2)≠1),add_zero] at J
    exact J
  · change cf d q=cf d s
    have J:=congrArg (cf (lift 1 d)) H
    simp only [cf_add,coefficient_sector,coefficient_other N (by decide : (1:Fin 2)≠0),zero_add] at J
    exact J

def inSector{n:ℕ}(b:Fin 2)(d:Exp n):Prop:=∀i,d i%2=b.val
instance {n:ℕ}(b:Fin 2):DecidablePred (inSector (n:=n) b):=by
  intro d
  unfold inSector
  infer_instance
def extracted{n:ℕ}(b:Fin 2)(p:P n):P n:=by
  classical
  exact ∑d∈p.support.filter (inSector b),monomial (half d) (cf d p)
theorem actual_extract {n:ℕ}(b:Fin 2)(p:P n):
    sector b (extracted b p)=
      ∑d∈p.support.filter (inSector b),monomial d (cf d p):=by
  classical
  rw [extracted,sector_sum]
  apply sum_congr rfl
  intro d D
  rw [sector_monomial,lift_half _ _ (mem_filter.mp D).2]
theorem full_sign_rep {n:ℕ}(p:P n)(H:∀s:Finset (Fin n),flip s p=p):
    p=sector 0 (extracted 0 p):=by
  classical
  rw [actual_extract]
  have F:p.support.filter (inSector 0)=p.support:=by
    apply filter_eq_self.mpr
    intro d D i
    have E:Even (d i):=(full_signs_iff p).mp H d (mem_support_iff.mp D) i
    exact Nat.even_iff.mp E
  rw [F]
  exact p.as_sum
theorem pair_sign_rep {n:ℕ}(N:0 < n)(p:P n)
    (H:∀i j:Fin n,i≠j→flip {i,j} p=p):
    p=sector 0 (extracted 0 p)+sector 1 (extracted 1 p):=by
  classical
  rw [actual_extract,actual_extract]
  have U:p.support.filter (inSector 0) ∪ p.support.filter (inSector 1)=p.support:=by
    ext d
    simp only [mem_union,mem_filter]
    constructor
    · rintro (⟨D,_⟩|⟨D,_⟩)<;>exact D
    · intro D
      have E:∀i j:Fin n,d i%2=d j%2:=(pair_signs_iff p).mp H d (mem_support_iff.mp D)
      have M:d ⟨0,N⟩%2=0∨d ⟨0,N⟩%2=1:=by omega
      rcases M with Z|Z
      · exact Or.inl ⟨D,fun i↦(E i ⟨0,N⟩).trans Z⟩
      · exact Or.inr ⟨D,fun i↦(E i ⟨0,N⟩).trans Z⟩
  have S:Disjoint (p.support.filter (inSector 0)) (p.support.filter (inSector 1)):=by
    apply disjoint_left.mpr
    intro d A B
    have X:=(mem_filter.mp A).2 ⟨0,N⟩
    have Y:=(mem_filter.mp B).2 ⟨0,N⟩
    omega
  rw [←sum_union S,U]
  exact p.as_sum
#print axioms sector_injective
#print axioms sectors_unique
#print axioms full_sign_rep
#print axioms pair_sign_rep
end AdS5CFT4.Localization.OrientifoldCartan
