import AdS5CFT4.Localization.AnnularTransferExcitation
/-! The actual pair transfer weights of distinct particle–hole states.
The missing occupied orbital is a genuine zero row, not an assumed
spectral orthogonality. The surviving diagonal picks up r^(j-i)
relative to the occupied sea weight. -/
open Real MeasureTheory Finset Matrix
noncomputable section
namespace AdS5CFT4.Localization.AnnularTransfer
open WilsonMultiplicative JointHermite Annular
open scoped BigOperators Matrix

def weight {N:ℕ}(a:Fin N→ℕ)(r:ℝ):ℝ := r^(∑i,a i)
def normalization(N:ℕ)(r:ℝ):ℝ:=(N.factorial:ℝ)*weight (sea N) r
def mixedNorm {N:ℕ}(a b:Fin N→ℕ)(r c:ℝ):ℝ:=
    (∫z,wave a (left z)*wave b (right r c z) ∂measure N)/normalization N r

theorem normalization_ne(N:ℕ){r:ℝ}(R:r≠0):normalization N r≠0:=by
  exact mul_ne_zero (by positivity) (pow_ne_zero _ R)

theorem basis_diag {N:ℕ}(a:Fin N→ℕ)(A:Function.Injective a)(r c:ℝ)(HR:r^2+c^2=1):
    (∫z,wave a (left z)*wave a (right r c z) ∂measure N)=(N.factorial:ℝ)*weight a r:=by
  rw [basis_contract a a r c HR]
  have E:Matrix.of (fun i j:Fin N=>if a i=a j then r^(a j) else 0)=
      Matrix.diagonal (fun j=>r^(a j)):=by
    ext i j
    by_cases J:i=j
    · subst j;simp
    · simp [J,show a i≠a j from fun h=>J (A h)]
  rw [E,det_diagonal,Finset.prod_pow_eq_pow_sum]
  rfl

theorem vac_norm(N:ℕ)(r c:ℝ)(HR:r^2+c^2=1)(R:r≠0):
    mixedNorm (sea N) (sea N) r c=1:=by
  unfold mixedNorm
  rw [basis_diag (sea N) Fin.val_injective r c HR]
  exact div_self (normalization_ne N R)

theorem vanish_row {N:ℕ}(a b:Fin N→ℕ)(r c:ℝ)(HR:r^2+c^2=1)
    (i:Fin N)(I:∀j,a i≠b j):mixedNorm a b r c=0:=by
  unfold mixedNorm
  rw [basis_contract a b r c HR]
  rw [det_eq_zero_of_row_eq_zero i (fun j=>by simp [I j]),mul_zero,zero_div]

theorem vanish_col {N:ℕ}(a b:Fin N→ℕ)(r c:ℝ)(HR:r^2+c^2=1)
    (j:Fin N)(J:∀i,a i≠b j):mixedNorm a b r c=0:=by
  unfold mixedNorm
  rw [basis_contract a b r c HR]
  rw [det_eq_zero_of_column_eq_zero j (fun i=>by simp [J i]),mul_zero,zero_div]

theorem excite_injective {N:ℕ}(i:Fin N)(j:ℕ)(J:N≤j):Function.Injective (excite i j):=by
  intro a b E
  by_cases A:a=i <;> by_cases B:b=i
  · exact A.trans B.symm
  · simp [excite,sea,A,B] at E
    exact False.elim (by have:=b.isLt;omega)
  · simp [excite,sea,A,B] at E
    exact False.elim (by have:=a.isLt;omega)
  · apply Fin.val_injective
    simpa [excite,sea,A,B] using E

theorem sea_left_zero {N:ℕ}(i:Fin N)(j:ℕ)(J:N≤j)(r c:ℝ)(HR:r^2+c^2=1):
    mixedNorm (sea N) (excite i j) r c=0:=by
  apply vanish_col _ _ _ _ HR i
  intro k
  simp only [excite,Function.update_self,sea]
  have:=k.isLt;omega

theorem sea_right_zero {N:ℕ}(i:Fin N)(j:ℕ)(J:N≤j)(r c:ℝ)(HR:r^2+c^2=1):
    mixedNorm (excite i j) (sea N) r c=0:=by
  apply vanish_row _ _ _ _ HR i
  intro k
  simp only [excite,Function.update_self,sea]
  have:=k.isLt;omega

theorem weight_excite {N:ℕ}(i:Fin N)(j:ℕ)(J:N≤j)(r:ℝ):
    weight (excite i j) r=weight (sea N) r*r^(j-i.val):=by
  have S:(∑k,excite i j k)=(∑k,sea N k)+(j-i.val):=by
    have A:=Finset.sum_erase_add (s:=univ) (f:=excite i j) (mem_univ i)
    have B:=Finset.sum_erase_add (s:=univ) (f:=sea N) (mem_univ i)
    have E:(∑k∈univ.erase i,excite i j k)=∑k∈univ.erase i,sea N k:=by
      apply sum_congr rfl
      intro k K
      exact Function.update_of_ne (mem_erase.mp K).1 _ _
    rw [E] at A
    rw [show excite i j i=j by simp [excite]] at A
    change _+i.val=_ at B
    have:=i.isLt
    omega
  unfold weight;rw [S,pow_add]

theorem excite_norm {N:ℕ}(i:Fin N)(j:ℕ)(J:N≤j)(r c:ℝ)(HR:r^2+c^2=1)(R:r≠0):
    mixedNorm (excite i j) (excite i j) r c=r^(j-i.val):=by
  unfold mixedNorm
  rw [basis_diag _ (excite_injective i j J) r c HR,weight_excite i j J r,←mul_assoc]
  change normalization N r*r^(j-i.val)/normalization N r=_
  rw [mul_comm, mul_div_assoc,div_self (normalization_ne N R),mul_one]

theorem excite_distinct {N:ℕ}(i k:Fin N)(j l:ℕ)(J:N≤j)(L:N≤l)
    (r c:ℝ)(HR:r^2+c^2=1)(D:i≠k ∨ j≠l):
    mixedNorm (excite i j) (excite k l) r c=0:=by
  by_cases H:j=l
  · have I:i≠k:=D.resolve_right (not_not_intro H)
    apply vanish_row _ _ _ _ HR k
    intro z E
    by_cases Z:z=k
    · subst z;simp [excite,sea,Ne.symm I] at E
      have:=k.isLt;omega
    · simp [excite,sea,Ne.symm I,Z] at E
      exact Z (Fin.val_injective E.symm)
  · apply vanish_row _ _ _ _ HR i
    intro z E
    by_cases Z:z=k
    · subst z;exact H (by simpa [excite] using E)
    · simp [excite,sea,Z] at E
      have:=z.isLt;omega

#print axioms vac_norm
#print axioms excite_norm
#print axioms excite_distinct
end AdS5CFT4.Localization.AnnularTransfer
