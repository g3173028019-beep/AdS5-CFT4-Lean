import AdS5CFT4.SUSY.TwistSixCasimirSquare

/-! # All-spin sum of the genuine mixed twist-six primary cut
Two resolvents are separately absolutely convergent, dominated by the
2233 tree. The difference is the true positive 2222 moment from both
orthogonal OPE vectors; no use of formal interchange of spin and level. -/
open Real Finset
noncomputable section
namespace AdS5CFT4.SUSY.MixedCut
open TwistFour MixedRow OneLoopLC

def col (b:Bool)(z:ℝ)(i:ℕ):=head (1+2*i)*block (2*i) z/d b (2*i)
def part (z:ℝ)(i:ℕ):=singletWeight (2*i)*block (2*i) z
def sum6 (z:ℝ):=∑'i,part z i
def term6 (b:Bool)(z:ℝ)(n i:ℕ):=terms 1 z n i/d b (2*i)
def co (n:ℕ):=9*(7*tE n-6*tH n)

theorem joint {z:ℝ}(h:0≤z)(p:z<1):Summable (Function.uncurry (terms 1 z)):=by
  apply (summable_prod_of_nonneg (fun t↦positive_terms 1 t.1 t.2 h)).mpr
  refine ⟨fun n↦(finite_sum 1 z n).summable,?_⟩
  simp only [(finite_sum 1 z _).tsum_eq]
  apply ((integrated_series h p).summable.mul_left 40).congr;intro n;rw [←coefficient];ring

theorem weighted_joint (b:Bool){z:ℝ}(h:0≤z)(p:z<1):Summable (Function.uncurry (term6 b z)):=by
  apply Summable.of_nonneg_of_le (fun k↦div_nonneg (positive_terms 1 k.1 k.2 h) (dpos _ _).le) _ (joint h p)
  intro k;exact div_le_self (positive_terms 1 k.1 k.2 h) (d_one _ _)

theorem fixed_row (b:Bool)(z:ℝ)(n:ℕ):HasSum (term6 b z n) (z^n*explicit b n):=by
  rw [←exact,cf,mul_sum]
  have R:HasSum (term6 b z n) (∑i∈range (n+1),term6 b z n i):=hasSum_sum_of_ne_finset_zero (by
    intro i hi;rw [mem_range] at hi;simp [term6,terms,band,show ¬2*i≤n by omega])
  convert R using 1;apply sum_congr rfl;intro i hi;unfold term6 terms mark;ring

theorem fixed_col (b:Bool){z:ℝ}(h:0≤z)(p:z<1)(i:ℕ):HasSum (fun n↦term6 b z n i) (col b z i):=
  (col_sum 1 i h p).div_const (d b (2*i))

theorem resolvent_sum (b:Bool){z:ℝ}(h:0≤z)(p:z<1):
   Summable (col b z) ∧ HasSum (fun n↦z^n*explicit b n) (∑'i,col b z i):=by
  have J:=weighted_joint b h p
  have P(n i:ℕ):0≤term6 b z n i:=div_nonneg (positive_terms 1 n i h) (dpos _ _).le
  have A:=(summable_prod_of_nonneg (f:=fun t:ℕ×ℕ↦term6 b z t.2 t.1) (fun t↦P t.2 t.1)).mp J.prod_symm
  have B:=(summable_prod_of_nonneg (f:=Function.uncurry (term6 b z)) (fun t↦P t.1 t.2)).mp J
  have C:=J.tsum_comm
  simp only [(fixed_row b z _).tsum_eq,(fixed_col b h p _).tsum_eq] at C
  refine ⟨A.2.congr (fun i↦(fixed_col b h p i).tsum_eq),?_⟩
  rw [C];exact (B.2.congr (fun n↦(fixed_row b z n).tsum_eq)).hasSum

theorem actual {z:ℝ}(h:0≤z)(p:z<1):
    Summable (part z) ∧ HasSum (seq co z) (sum6 z):=by
  have A:=resolvent_sum true h p;have B:=resolvent_sum false h p
  have W(i:ℕ):part z i=9*(7*col true z i-6*col false z i):=by
    unfold part col;rw [resolvents];simp [d,E,Hh];ring
  have J:=(((A.1.hasSum.mul_left 7).sub (B.1.hasSum.mul_left 6)).mul_left 9).congr_fun W
  refine ⟨J.summable,?_⟩;unfold sum6;rw [J.tsum_eq]
  apply (((A.2.mul_left 7).sub (B.2.mul_left 6)).mul_left 9).congr_fun
  intro n;simp [seq,co,explicit];ring

#print axioms actual
end AdS5CFT4.SUSY.MixedCut
