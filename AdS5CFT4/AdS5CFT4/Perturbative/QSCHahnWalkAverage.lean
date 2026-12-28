import AdS5CFT4.Perturbative.QSCHahnWalkWeights

/-! Sum genuine closed paths using the uniform bulk estimate.
Only at most 2r initial sites can encounter a boundary in r steps.
The finite-N empirical moment estimate is quantitative for every
fixed exponent; it does not assume a thermodynamic root density. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Real Finset

def badSite(S r:ℕ)(i:Fin S):Prop:=¬(r ≤ i.val ∧ i.val+r < S)
instance (S r:ℕ)(i:Fin S):Decidable (badSite S r i):=
    inferInstanceAs (Decidable (¬(r ≤ i.val ∧ i.val+r < S)))

theorem bad_site_count(S r:ℕ):((univ.filter (badSite S r)).card)≤2*r:=by
  let f:{i:Fin S//badSite S r i}→Fin r×Bool:=fun i=>
    if H:i.val.val<r then (⟨i.val.val,H⟩,false) else
      (⟨S-1-i.val.val,by have B:=i.property;unfold badSite at B;omega⟩,true)
  have F:Function.Injective f:=by
    intro i j E
    have E₁:=congrArg (fun p:Fin r×Bool=>p.1.val) E
    have E₂:=congrArg Prod.snd E
    by_cases A:i.val.val<r <;>by_cases B:j.val.val<r <;>simp [f,A,B] at E₁ E₂
    all_goals
      apply Subtype.ext
      apply Fin.ext
      have I:=i.val.isLt
      have J:=j.val.isLt
      omega
  rw [←Fintype.card_subtype]
  have C:=Fintype.card_le_of_injective f F
  simpa [Fintype.card_prod,Nat.mul_comm] using C

def closedWords(k:ℕ):Finset (Word (2*k)):=univ.filter (fun w=>disp (2*k) w=0)
def rowMoment(S k:ℕ)(i:Fin S):ℝ:=
    ∑w∈closedWords k,pathWeight S (2*k) (i.val:ℤ) w
def refRow(S k:ℕ)(i:Fin S):ℝ:=
    (Nat.choose (2*k) k:ℝ)*(gridWeight S i.val)^k

theorem row_reference_sum(S k:ℕ)(i:Fin S):
    (∑_w∈closedWords k,(gridWeight S i.val)^k)=refRow S k i:=by
  rw [sum_const,closedWords,true_closed_count,nsmul_eq_mul]
  rfl

theorem exact_even_rows(S k:ℕ):(∑i:Fin S,(eigval S i)^(2*k))=∑i:Fin S,rowMoment S k i:=by
  rw [actual_closed_trace]
  apply sum_congr rfl;intro i _
  rw [←sum_filter,rowMoment,closedWords]

theorem generic_row_error(S k:ℕ)(i:Fin S)(δ:ℝ)
    (E:∀w∈closedWords k,|pathWeight S (2*k) (i.val:ℤ) w-(gridWeight S i.val)^k|≤δ):
    |rowMoment S k i-refRow S k i|≤(Nat.choose (2*k) k:ℝ)*δ:=by
  rw [rowMoment,←row_reference_sum,←sum_sub_distrib]
  calc
    _≤∑w∈closedWords k,|pathWeight S (2*k) (i.val:ℤ) w-(gridWeight S i.val)^k|:=
      abs_sum_le_sum_abs _ _
    _≤∑_w∈closedWords k,δ:=sum_le_sum E
    _=_:=by rw [sum_const,closedWords,true_closed_count,nsmul_eq_mul]

theorem local_bulk_error(S k:ℕ)(S0:2≤S)(i:Fin S)(H:¬badSite S (2*k) i):
    |rowMoment S k i-refRow S k i|≤(Nat.choose (2*k) k:ℝ)*
      (((2*k:ℕ):ℝ)*(((2*k:ℕ):ℝ)+1)/(S:ℝ)):=by
  have A:2*k ≤ i.val ∧ i.val+2*k < S:=by simpa [badSite] using H
  apply generic_row_error
  intro w W
  have K:downs (2*k) w=k:=(closed_word_iff k w).mp (mem_filter.mp W).2
  have E:=complete_bulk_weights S i.val (2*k) S0 A.1 A.2 w
  rwa [K] at E

theorem local_any_error(S k:ℕ)(S0:2≤S)(i:Fin S):
    |rowMoment S k i-refRow S k i|≤(Nat.choose (2*k) k:ℝ)*1:=by
  apply generic_row_error
  intro w _
  have A:=pathWeight_bounds S S0 (2*k) (i.val:ℤ) w
  have B:=gridWeight_bounds S i.val S0 i.isLt
  have C:0≤(gridWeight S i.val)^k:=pow_nonneg B.1 _
  have D:(gridWeight S i.val)^k≤1:=pow_le_one₀ B.1 B.2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def meanMoment(S r:ℕ):ℝ:=(∑i:Fin S,(eigval S i)^r)/(S:ℝ)
def meanRef(S k:ℕ):ℝ:=(∑i:Fin S,refRow S k i)/(S:ℝ)

theorem average_error(S k:ℕ)(S0:2≤S):
    |meanMoment S (2*k)-meanRef S k|≤
      (Nat.choose (2*k) k:ℝ)*
        (((2*k:ℕ):ℝ)*(((2*k:ℕ):ℝ)+1)+2*((2*k:ℕ):ℝ))/(S:ℝ):=by
  let C:ℝ:=(Nat.choose (2*k) k:ℝ)
  let δ:ℝ:=((2*k:ℕ):ℝ)*(((2*k:ℕ):ℝ)+1)/(S:ℝ)
  have C0:0≤C:=by unfold C;positivity
  have D0:0≤δ:=by unfold δ;positivity
  have P:0<(S:ℝ):=by exact_mod_cast (show 0<S by omega)
  have pointErr (i:Fin S):|rowMoment S k i-refRow S k i|≤
      C*δ+(if badSite S (2*k) i then C else 0):=by
    by_cases H:badSite S (2*k) i
    · rw [if_pos H]
      have A:=local_any_error S k S0 i
      change _≤C*1 at A
      nlinarith [mul_nonneg C0 D0]
    · rw [if_neg H,add_zero]
      exact local_bulk_error S k S0 i H
  have G:((univ.filter (badSite S (2*k))).card:ℝ)≤2*((2*k:ℕ):ℝ):=by
    exact_mod_cast bad_site_count S (2*k)
  unfold meanMoment meanRef
  rw [exact_even_rows,←sub_div,←sum_sub_distrib,abs_div,abs_of_pos P]
  apply (div_le_div_of_nonneg_right _ P.le)
  calc
    _≤∑i:Fin S,|rowMoment S k i-refRow S k i|:=abs_sum_le_sum_abs _ _
    _≤∑i:Fin S,(C*δ+(if badSite S (2*k) i then C else 0)):=sum_le_sum (fun i _=>pointErr i)
    _=(S:ℝ)*(C*δ)+((univ.filter (badSite S (2*k))).card:ℝ)*C:=by
      rw [sum_add_distrib,←sum_filter,sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul]
    _≤(S:ℝ)*(C*δ)+2*((2*k:ℕ):ℝ)*C:=add_le_add le_rfl (mul_le_mul_of_nonneg_right G C0)
    _=_:=by unfold C δ;field_simp [P.ne'] <;>ring

#print axioms average_error
end AdS5CFT4.Perturbative.QSC.Hahn
