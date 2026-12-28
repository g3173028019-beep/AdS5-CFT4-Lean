import AdS5CFT4.Perturbative.TorusC111PairAlgebra
/-! True absolutely convergent pair sum. The unconstrained odd
double sum vanishes. Removing the anti-diagonal, exactly where
the third torus momentum vanishes, produces the single E3 sum.
No subtraction of individually divergent lattice sums. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Torus
open Complex Real EisensteinSeries
open scoped UpperHalfPlane

def rawMomentum(z:ℍ)(k:Labels):ℂ:=(k 0:ℂ)*(z:ℂ)+k 1

theorem raw_neg(z:ℍ)(k:Labels):rawMomentum z (-k)= -rawMomentum z k:=by
  unfold rawMomentum
  simp only [Pi.neg_apply,Int.cast_neg]
  ring

theorem raw_add(z:ℍ)(k l:Labels):rawMomentum z (k+l)=rawMomentum z k+rawMomentum z l:=by
  unfold rawMomentum
  simp only [Pi.add_apply,Int.cast_add]
  ring

theorem raw_zero(z:ℍ):rawMomentum z 0=0:=by simp [rawMomentum]

theorem raw_nonzero(z:ℍ)(k:Labels)(hk:k≠0):rawMomentum z k≠0:=by
  intro H
  have E:=congrArg Complex.im H
  simp [rawMomentum,Complex.mul_im] at E
  have E0:k 0=0:=E.resolve_right z.im_ne_zero
  have E1:k 1=0:=by
    have R:=congrArg Complex.re H
    simp [rawMomentum,Complex.mul_re,E0] at R
    exact R
  apply hk
  funext i
  fin_cases i <;> simp [E0,E1]

theorem inverse_norm_summable(z:ℍ)(n:ℕ)(hn:2<n):
    Summable fun k:Labels=>(‖rawMomentum z k‖^n)⁻¹:=by
  have N:(2:ℝ)<n:=by exact_mod_cast hn
  have S:=EisensteinSeries.summable_one_div_norm_rpow (k:=(n:ℝ)) N
  apply (S.mul_left ((r z)^(-(n:ℝ)))).of_nonneg_of_le
  · intro k;positivity
  · intro k
    rw [←Real.rpow_natCast,←Real.rpow_neg (norm_nonneg (rawMomentum z k))]
    exact summand_bound z (k:=(n:ℝ)) (by positivity) k

def rawPair(z:ℍ)(p:Labels×Labels):ℝ:=pairTerm (rawMomentum z p.1) (rawMomentum z p.2)

theorem rawPair_abs_summable(z:ℍ):Summable (fun p=>‖rawPair z p‖):=by
  have H:=inverse_norm_summable z 3 (by decide)
  apply (H.mul_of_nonneg H (fun k=>by positivity) (fun k=>by positivity)).of_nonneg_of_le
  · intro p;exact norm_nonneg _
  · intro p
    exact pairTerm_bound (rawMomentum z p.1) (rawMomentum z p.2)

theorem rawPair_summable(z:ℍ):Summable (rawPair z):=(rawPair_abs_summable z).of_norm

theorem rawPair_zero_sum(z:ℍ):∑' p,rawPair z p=0:=by
  let E:Labels×Labels≃Labels×Labels:=(Equiv.neg Labels).prodCongr (Equiv.refl Labels)
  have H:=E.tsum_eq (rawPair z)
  have P(p:Labels×Labels):rawPair z (E p)= -rawPair z p:=by
    change pairTerm (rawMomentum z (-p.1)) (rawMomentum z p.2)=_
    rw [raw_neg,pairTerm_neg_left]
    rfl
  simp_rw [P,tsum_neg] at H
  linarith

def removedPair(z:ℍ)(p:Labels×Labels):ℝ:=if p.2= -p.1 then rawPair z p else 0
def keptPair(z:ℍ)(p:Labels×Labels):ℝ:=if p.2= -p.1 then 0 else rawPair z p

theorem removed_abs_summable(z:ℍ):Summable fun p=>‖removedPair z p‖:=by
  apply (rawPair_abs_summable z).of_nonneg_of_le (fun _=>norm_nonneg _)
  intro p
  unfold removedPair
  split_ifs <;> simp

theorem kept_abs_summable(z:ℍ):Summable fun p=>‖keptPair z p‖:=by
  apply (rawPair_abs_summable z).of_nonneg_of_le (fun _=>norm_nonneg _)
  intro p
  unfold keptPair
  split_ifs <;> simp

def e3Raw(z:ℍ):ℝ:=∑' k:Labels,(‖rawMomentum z k‖^6)⁻¹

theorem removed_sum(z:ℍ):∑' p,removedPair z p= -e3Raw z:=by
  have S:Summable (removedPair z):=(removed_abs_summable z).of_norm
  rw [S.tsum_prod]
  have T(p:Labels):(∑' q:Labels,removedPair z (p,q))= -(‖rawMomentum z p‖^6)⁻¹:=by
    change (∑' q:Labels,if q= -p then rawPair z (p,q) else 0)=_
    rw [tsum_ite_eq]
    unfold rawPair
    rw [raw_neg,pairTerm_neg_diag]
  simp_rw [T,tsum_neg]
  rfl

theorem kept_pair_sum(z:ℍ):∑' p,keptPair z p=e3Raw z:=by
  have H:=((removed_abs_summable z).of_norm).tsum_add ((kept_abs_summable z).of_norm)
  have E(p:Labels×Labels):removedPair z p+keptPair z p=rawPair z p:=by
    unfold removedPair keptPair
    split_ifs <;> simp
  simp_rw [E,rawPair_zero_sum,removed_sum] at H
  linarith

#print axioms rawPair_abs_summable
#print axioms kept_pair_sum
end AdS5CFT4.Perturbative.Torus
