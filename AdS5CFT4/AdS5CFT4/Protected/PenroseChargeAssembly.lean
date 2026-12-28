import AdS5CFT4.Protected.PenroseChargeCoefficientBinding
noncomputable section
namespace AdS5CFT4.Protected.PenroseCharge
open MvPolynomial Finset
open scoped Classical
lemma rowExp_zero(J a:ℕ):rowExp J a 0=J+a:=by simp [rowExp]
lemma rowExp_one(J a:ℕ):rowExp J a 1=a:=by simp [rowExp]
lemma rowExp_inj(J:ℕ):Function.Injective (rowExp J):=by
 intro a b h;have E:=congrArg (fun e:E2=>e 1) h;simpa only [rowExp_one] using E
lemma rowExp_of_charge(J:ℕ)(m:E2)(h:m 0=J+m 1):m=rowExp J (m 1):=by
 apply Finsupp.ext;intro i;fin_cases i
 · exact h.trans (rowExp_zero J (m 1)).symm
 · exact (rowExp_one J (m 1)).symm
lemma join_deg(m:E2)(d:E4):(join m d).degree=m 0+m 1+d.degree:=by
 rw [Finsupp.degree_eq_sum,Finsupp.degree_eq_sum,Fin.sum_univ_add (a:=2) (b:=4)]
 simp only [join_left,join_right,Fin.sum_univ_two]
lemma join_zero(m:E2)(d:E4):join m d 0=m 0:=join_left m d 0
lemma join_one(m:E2)(d:E4):join m d 1=m 1:=join_left m d 1
def assembleQ(J r:ℕ):TShell r→ₗ[ℂ]Q:=∑a∈range (r/2+1), (((monomial (rowExp J a):T→ₗ[T]Q).restrictScalars ℂ).comp ((rowSeq J a).comp (TShell r).subtype))
lemma assembleQ_read(J r:ℕ)(f:TShell r):assembleQ J r f=∑a∈range (r/2+1),monomial (rowExp J a) (rowSeq J a f.val):=by simp [assembleQ,LinearMap.sum_apply]
lemma assembled_row(J r a:ℕ)(f:TShell r):(assembleQ J r f).coeff (rowExp J a)=rowSeq J a f.val:=by
 rw [assembleQ_read,coeff_sum]
 by_cases h:a∈range (r/2+1)
 · rw [sum_eq_single a]
   · simp
   · intro b _ hb
     have E:rowExp J a≠rowExp J b:=fun E=>hb ((rowExp_inj J E).symm)
     simp [coeff_monomial,E]
   · intro k;exact False.elim (k h)
 · rw [row_finite J a r f.val f.property (by simp only [mem_range,not_lt] at h;omega)]
   apply sum_eq_zero;intro b hb
   have E:rowExp J a≠rowExp J b:=by intro E;apply h;rw [rowExp_inj J E];exact hb
   simp [coeff_monomial,E]
lemma assembled_off(J r:ℕ)(f:TShell r)(m:E2)(h:m 0≠J+m 1):(assembleQ J r f).coeff m=0:=by
 rw [assembleQ_read,coeff_sum];apply sum_eq_zero;intro a _
 have E:m≠rowExp J a:=by intro E;apply h;rw [E,rowExp_zero,rowExp_one]
 simp [coeff_monomial,E]
lemma assembled_coeff(J r:ℕ)(f:TShell r)(m:E2):(assembleQ J r f).coeff m=if m 0=J+m 1 then rowSeq J (m 1) f.val else 0:=by
 by_cases h:m 0=J+m 1
 · rw [if_pos h];let a:=m 1
   change _=rowSeq J a f.val
   have E:m=rowExp J a:=rowExp_of_charge J m h
   rw [E,assembled_row]
 · rw [if_neg h,assembled_off J r f m h]
def assemble(J r:ℕ):TShell r→ₗ[ℂ]P:=split.symm.toLinearMap.comp (assembleQ J r)
lemma split_assemble(J r:ℕ)(f:TShell r):split (assemble J r f)=assembleQ J r f:=by simp [assemble]
lemma assemble_inj(J r:ℕ):Function.Injective (assemble J r):=by
 intro f g h;apply Subtype.ext
 have E:=congrArg (fun p:P=>(split p).coeff (rowExp J 0)) h
 simpa only [split_assemble,assembled_row,row_zero] using E
def angularSpace(J r:ℕ):Submodule ℂ P:=(assemble J r).range
theorem actual_assembled_rank(J r:ℕ):Module.finrank ℂ (angularSpace J r)=(r+3).choose 3:=by
 rw [←transverse_rank r]
 exact (LinearEquiv.ofInjective (assemble J r) (assemble_inj J r)).finrank_eq.symm
#print axioms assembled_row
#print axioms assembled_coeff
#print axioms actual_assembled_rank
end AdS5CFT4.Protected.PenroseCharge
