import AdS5CFT4.Perturbative.BESAllWeakBound
/-! # A genuine uniform tail estimate beyond the c₂₃ term.
The remaining physical phase starts at order g⁸ (fixed real momenta),
not just a formal leading term in a doubly infinite sum. The only
possible lower total charge after (2,3) has equal parity and vanishes.
The actual half-geometric product majorant is summable. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real
set_option backward.isDefEq.respectTransparency false
def tailTerm (g p q:ℝ) (k:ℕ×ℕ):ℝ:=if k=(0,1) then 0 else allTerm g p q k
theorem tail_indices (g p q:ℝ) (n m:ℕ) (H:n+m<3):tailTerm g p q (n,m)=0:=by
  unfold tailTerm
  by_cases K:(n,m)=(0,1)
  · simp [K]
  rw [if_neg K]
  unfold allTerm
  dsimp only
  by_cases E:n<m
  · rw [if_pos E]
    have J:n=0 ∧ m=2:=by
      have P:¬(n=0 ∧ m=1):=by intro U;exact K (by simp [U.1,U.2])
      omega
    rw [coefficient_parity g n m (by omega),zero_mul]
  · rw [if_neg E]
theorem charge_product_tail (r:ℝ) (R:0≤r) (S:r≤1/2) (n m:ℕ) (N:3≤n+m):
    r^(n+1)*r^(m+1)≤r^5*8*((1/2:ℝ)^n)*((1/2:ℝ)^m):=by
  have E:n+1+(m+1)=5+(n+m-3):=by omega
  rw [←pow_add,E,pow_add]
  have A:(1/2:ℝ)^(n+m-3)=8*((1/2:ℝ)^n)*((1/2:ℝ)^m):=by
    have B:3+(n+m-3)=n+m:=by omega
    have C:=congrArg (fun k:ℕ=>(1/2:ℝ)^k) B
    rw [pow_add,pow_add] at C
    norm_num at C
    linarith
  calc
    _≤r^5*((1/2:ℝ)^(n+m-3)):=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ R S _) (by positivity)
    _=_:=by rw [A];ring
theorem tail_term_bound (g p q:ℝ) (G:|g|≤1/8) (k:ℕ×ℕ):
    |tailTerm g p q k|≤1048576*|g|^8*zeta 3*((1/2:ℝ)^k.1)*((1/2:ℝ)^k.2):=by
  have M:0≤zeta 3:=(zetaPos (by decide)).le
  let r:=chargeRadius g p q
  have R:0≤r:=chargeRadius_nonneg _ _ _
  have F:r≤4*|g|:=radius_small _ _ _
  have S:r≤1/2:=by linarith
  rcases k with ⟨n,m⟩
  dsimp only
  by_cases N:n+m<3
  · rw [tail_indices g p q n m N,abs_zero];positivity
  have E:|tailTerm g p q (n,m)|≤|allTerm g p q (n,m)|:=by unfold tailTerm;split <;>simp [abs_nonneg]
  have V:0≤128*|g|^3*zeta 3:=by positivity
  have A:=mul_le_mul_of_nonneg_left (charge_product_tail r R S n m (by omega)) V
  have B:r^5≤(4*|g|)^5:=pow_le_pow_left₀ R F _
  apply E.trans
  apply (allTerm_cubic_bound g p q (n,m)).trans
  calc
    _=(128*|g|^3*zeta 3)*(r^(n+1)*r^(m+1)):=by change _=(128*|g|^3*zeta 3)*(r^(n+1)*r^(m+1));ring
    _≤(128*|g|^3*zeta 3)*(r^5*8*((1/2:ℝ)^n)*((1/2:ℝ)^m)):=A
    _≤(128*|g|^3*zeta 3)*((4*|g|)^5*8*((1/2:ℝ)^n)*((1/2:ℝ)^m)):=by gcongr
    _=_:=by ring
theorem half_prod_sum: (∑'k:ℕ×ℕ,(1/2:ℝ)^k.1*(1/2:ℝ)^k.2)=4:=by
  have S:=summable_geometric_of_lt_one (by norm_num:0≤(1/2:ℝ)) (by norm_num:(1/2:ℝ)<1)
  have E:=S.tsum_mul_tsum S (S.mul_of_nonneg S (fun _=>by positivity) (fun _=>by positivity))
  rw [tsum_geometric_of_lt_one (by norm_num :0≤(1/2:ℝ)) (by norm_num :(1/2:ℝ)<1)] at E
  norm_num at E
  exact E.symm
theorem phase_tail_eq (g p q:ℝ):theta g p q-theta23 g p q=∑'k:ℕ×ℕ,tailTerm g p q k:=by
  unfold theta
  have E: (∑'k:ℕ×ℕ,allTerm g p q k)=allTerm g p q (0,1)+(∑'k:ℕ×ℕ,tailTerm g p q k):=
    (allPhase_summable g p q).tsum_eq_add_tsum_ite (0,1)
  rw [E,term23_actual];ring
theorem actual_full_leading_tail (g p q:ℝ) (G:|g|≤1/8):
    |theta g p q-theta23 g p q|≤4194304*|g|^8*zeta 3:=by
  have C:0≤1048576*|g|^8*zeta 3:=by positivity [(zetaPos (s:=3) (by decide)).le]
  have S:=summable_geometric_of_lt_one (by norm_num:0≤(1/2:ℝ)) (by norm_num:(1/2:ℝ)<1)
  have P:=S.mul_of_nonneg S (fun _=>by positivity) (fun _=>by positivity)
  have A:Summable (fun k:ℕ×ℕ=>1048576*|g|^8*zeta 3*((1/2:ℝ)^k.1)*((1/2:ℝ)^k.2)):=by
    convert P.mul_left (1048576*|g|^8*zeta 3) using 1 <;>funext k <;>ring
  have B:Summable (fun k:ℕ×ℕ=>|tailTerm g p q k|):=
    Summable.of_nonneg_of_le (fun _=>abs_nonneg _) (tail_term_bound g p q G) A
  have F:=B.tsum_le_tsum (tail_term_bound g p q G) A
  have K:(∑'k:ℕ×ℕ,1048576*|g|^8*zeta 3*((1/2:ℝ)^k.1)*((1/2:ℝ)^k.2))=4194304*|g|^8*zeta 3:=by
    have E:(fun k:ℕ×ℕ=>1048576*|g|^8*zeta 3*((1/2:ℝ)^k.1)*((1/2:ℝ)^k.2))=
      fun k=> (1048576*|g|^8*zeta 3)*(((1/2:ℝ)^k.1)*((1/2:ℝ)^k.2)):=by funext k;ring
    rw [E,tsum_mul_left,half_prod_sum];ring
  rw [K] at F
  rw [phase_tail_eq]
  have B':Summable (fun k:ℕ×ℕ=>‖tailTerm g p q k‖):=by simpa only [Real.norm_eq_abs] using B
  have J:=norm_tsum_le_tsum_norm B'
  simp only [Real.norm_eq_abs] at J
  exact J.trans F
end AdS5CFT4.Perturbative.BES
#print axioms AdS5CFT4.Perturbative.BES.actual_full_leading_tail
