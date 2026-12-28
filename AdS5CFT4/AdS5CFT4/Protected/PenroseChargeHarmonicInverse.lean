import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Data.Sym.Card
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Protected.PenroseCharge
open MvPolynomial Finset
open scoped Classical
abbrev T:=MvPolynomial (Fin 4) ℂ
abbrev TShell(r:ℕ):=homogeneousSubmodule (Fin 4) ℂ r
def lap4:T→ₗ[ℂ]T:=∑i:Fin 4,(pderiv i).toLinearMap.comp (pderiv i).toLinearMap
lemma lap4_read(f:T):lap4 f=∑i:Fin 4,pderiv i (pderiv i f):=by simp [lap4,LinearMap.sum_apply]
lemma lap4_hom{r:ℕ}(f:T)(hf:f.IsHomogeneous r):(lap4 f).IsHomogeneous (r-2):=by
 rw [lap4_read];apply IsHomogeneous.sum;intro i _;simpa [Nat.sub_sub] using (hf.pderiv (i:=i)).pderiv (i:=i)
lemma lap4_low{r:ℕ}(f:T)(hf:f.IsHomogeneous r)(h:r≤1):lap4 f=0:=by
 rw [lap4_read];apply sum_eq_zero;intro i _
 have H:(pderiv i f).IsHomogeneous 0:=by simpa [Nat.sub_eq_zero_of_le h] using hf.pderiv (i:=i)
 rw [←totalDegree_zero_iff_isHomogeneous,totalDegree_eq_zero_iff_eq_C] at H
 rw [H,pderiv_C]
def rate(J a:ℕ):ℂ:=4*((a+1:ℕ):ℂ)*((J+a+1:ℕ):ℂ)
lemma rate_ne(J a:ℕ):rate J a≠0:=by
 unfold rate;exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast (show a+1≠0 by omega))) (by exact_mod_cast (show J+a+1≠0 by omega))
def rowSeq(J:ℕ):ℕ→T→ₗ[ℂ]T
 | 0=>LinearMap.id
 | a+1=> (-(rate J a)⁻¹) • (lap4.comp (rowSeq J a))
lemma row_zero(J:ℕ)(f:T):rowSeq J 0 f=f:=rfl
lemma row_succ(J a:ℕ)(f:T):rowSeq J (a+1) f=(-(rate J a)⁻¹)•lap4 (rowSeq J a f):=rfl
theorem recurrence(J a:ℕ)(f:T):rate J a • rowSeq J (a+1) f+lap4 (rowSeq J a f)=0:=by
 rw [row_succ,smul_smul]
 have E:rate J a*(-(rate J a)⁻¹)=-1:=by field_simp [rate_ne J a]
 rw [E,neg_one_smul,neg_add_cancel]
theorem unique_rows(J:ℕ)(g:ℕ→T)(H:∀a:ℕ,rate J a • g (a+1)+lap4 (g a)=0)(a:ℕ):g a=rowSeq J a (g 0):=by
 induction a with
 | zero=>rfl
 | succ a ih=>
   calc
    _=(rate J a)⁻¹ • (rate J a • g (a+1)):=by rw [smul_smul,inv_mul_cancel₀ (rate_ne J a),one_smul]
    _=(rate J a)⁻¹ • -lap4 (g a):=by rw [eq_neg_of_add_eq_zero_left (H a)]
    _=_:=by rw [smul_neg,←neg_smul,ih,row_succ]
lemma row_hom(J a r:ℕ)(f:T)(hf:f.IsHomogeneous r):(rowSeq J a f).IsHomogeneous (r-2*a):=by
 induction a with
 | zero=>simpa [row_zero] using hf
 | succ a ih=>
   rw [row_succ]
   have H:=lap4_hom _ ih
   have E:(r-2*a)-2=r-2*(a+1):=by omega
   rw [E] at H
   simpa [Algebra.smul_def,MvPolynomial.algebraMap_eq] using H.C_mul (-(rate J a)⁻¹)
theorem row_finite(J a r:ℕ)(f:T)(hf:f.IsHomogeneous r)(ha:r<2*a):rowSeq J a f=0:=by
 induction a with
 | zero=>omega
 | succ a ih=>
   rw [row_succ]
   by_cases h:r<2*a
   · rw [ih h,map_zero,smul_zero]
   · rw [lap4_low _ (row_hom J a r f hf) (by omega),smul_zero]
def extension(J r:ℕ):TShell r→ₗ[ℂ](ℕ→T) where
 toFun f a:=rowSeq J a f.val
 map_add' f g:=by funext a;exact (rowSeq J a).map_add f.val g.val
 map_smul' c f:=by funext a;exact (rowSeq J a).map_smul c f.val
lemma extension_inj(J r:ℕ):Function.Injective (extension J r):=by
 intro f g h;apply Subtype.ext;exact congrFun h 0
def harmonicRows(J r:ℕ):Submodule ℂ (ℕ→T):=(extension J r).range
theorem actual_row_kernel(J r:ℕ)(g:ℕ→T):g∈harmonicRows J r↔(g 0).IsHomogeneous r ∧ ∀a:ℕ,rate J a • g (a+1)+lap4 (g a)=0:=by
 constructor
 · rintro ⟨f,rfl⟩
   exact ⟨f.property,fun a=>recurrence J a f.val⟩
 · rintro ⟨H,R⟩
   refine ⟨⟨g 0,H⟩,?_⟩
   funext a;exact (unique_rows J g R a).symm
lemma transverse_rank(r:ℕ):Module.finrank ℂ (TShell r)=(r+3).choose 3:=by
 let S:={d:Fin 4→₀ℕ | d.degree=r}
 let b:Sym (Fin 4) r≃S:=Sym.equivNatSum (Fin 4) r
 letI:Fintype S:=Fintype.ofEquiv (Sym (Fin 4) r) b
 unfold TShell
 rw [homogeneousSubmodule_eq_finsupp_supported]
 change Module.finrank ℂ (restrictSupport ℂ S)=_
 rw [Module.finrank_eq_card_basis (basisRestrictSupport ℂ S),←Fintype.card_congr b,Sym.card_sym_eq_choose,Fintype.card_fin,show 4+r-1=r+3 by omega]
 simpa using (Nat.choose_symm (n:=r+3) (k:=r) (by omega)).symm
theorem exact_harmonic_row_count(J r:ℕ):Module.finrank ℂ (harmonicRows J r)=(r+3).choose 3:=by
 rw [←transverse_rank r]
 exact (LinearEquiv.ofInjective (extension J r) (extension_inj J r)).finrank_eq.symm
#print axioms recurrence
#print axioms unique_rows
#print axioms row_finite
#print axioms actual_row_kernel
#print axioms exact_harmonic_row_count
end AdS5CFT4.Protected.PenroseCharge
