import AdS5CFT4.Gauge.RP5KKPrimary
/-! The actual *same* positive total-energy cutoff on all
primary and global AdS descendant excitations. The twice-energy
numerator includes true null-descendant gauge subtractions
already checked in KKWeylPrimaryChar. Descendant multiplicity is
choose(k+3,3), energy shift k, hence y^{2k}. All grouped pairs
are absolutely summable at 0<y<1; no independent cutoff removal
at fixed p is performed first. -/
noncomputable section
namespace AdS5CFT4.Gauge.RP5KK
open Real AdS5CFT4.Moduli.KKWeyl
theorem real_pair_hasSum {f g:ℕ→ℝ}{a b:ℝ}(hf:HasSum f a)(hg:HasSum g b):
    HasSum (fun q:ℕ×ℕ=>f q.1*g q.2) (a*b):=by
  have H:=(summable_mul_of_summable_norm hf.summable.norm hg.summable.norm).hasSum
  rw [←tsum_mul_tsum_of_summable_norm hf.summable.norm hg.summable.norm,hf.tsum_eq,hg.tsum_eq] at H
  exact H
def rawPair(y:ℝ)(q:ℕ×ℕ):ℝ:=
    y^(2*level q.1+2*q.2)*desc q.2*
      (primaryEnergy (level q.1) y+2*q.2*primaryChar (level q.1) y)/4
def totalEnergy(y:ℝ):ℝ:=∑'q:ℕ×ℕ,rawPair y q
theorem true_total_hasSum {y:ℝ}(hy:0<y)(hy1:y<1):
    HasSum (rawPair y) ((primaryESum y/(1-y^2)^4+
      8*primarySum y*y^2/(1-y^2)^5)/4):=by
  have T:‖y^2‖<1:=by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact pow_lt_one₀ hy.le hy1 (by norm_num)
  have A:=real_pair_hasSum (primary_energy_hasSum hy hy1) (desc_hasSum T)
  have B:=real_pair_hasSum (primary_hasSum hy hy1) (desc_first_hasSum T)
  have E:=(A.add (B.mul_left (2:ℝ))).mul_left (1/4:ℝ)
  convert E using 1
  · funext q
    unfold rawPair prim primE
    rw [pow_add,pow_mul]
    ring
  · ring
theorem actual_total_sum {y:ℝ}(hy:0<y)(hy1:y<1):
    totalEnergy y=(primaryESum y/(1-y^2)^4+8*primarySum y*y^2/(1-y^2)^5)/4:=
  (true_total_hasSum hy hy1).tsum_eq
theorem actual_absolute_pairs {y:ℝ}(hy:0<y)(hy1:y<1):Summable (fun q:ℕ×ℕ=>|rawPair y q|):=by
  simpa [Real.norm_eq_abs] using (true_total_hasSum hy hy1).summable.norm
#print axioms true_total_hasSum
#print axioms actual_total_sum
#print axioms actual_absolute_pairs
end AdS5CFT4.Gauge.RP5KK
