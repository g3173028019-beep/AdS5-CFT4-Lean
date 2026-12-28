import AdS5CFT4.Moduli.TorusMaxwellModular

/-! Actual absolutely summable six-integer harmonic flux partition
represented as the three complementary pair lattice. The factorization
and S/T law of this very sum use Tonelli/absolute convergence, not
a fitted definition of the three-pair product. -/
noncomputable section
namespace AdS5CFT4.Moduli.TorusMaxwell
open Complex
open scoped BigOperators
abbrev Triple:=Pair×Pair×Pair
def mFlux(p:Triple):Flux:=![p.1.1,p.2.1.1,p.2.2.1]
def nFlux(p:Triple):Flux:=![p.1.2,p.2.1.2,p.2.2.2]

def pairAt(x y:ℝ)(p:Pair):ℂ:=pairWeight x y p.1 p.2
def tripleWeight(x y:ℝ)(p:Triple):ℂ:=
    pairAt x y p.1*(pairAt x y p.2.1*pairAt x y p.2.2)

theorem literal_factor {g y:ℝ}(h:g^2=2*Real.pi/y)(yp:0<y)(x:ℝ)(p:Triple):
    fullHarmonicWeight g x (mFlux p) (nFlux p)=tripleWeight x y p:=by
  rw [factor_weight h yp]
  simp [mFlux,nFlux,tripleWeight,pairAt,Fin.prod_univ_three,mul_assoc]

theorem triple_summable(x:ℝ){y:ℝ}(yp:0<y):Summable (fun p:Triple=>tripleWeight x y p):=by
  have a:Summable (fun p:Pair=>‖pairAt x y p‖):=weight_summable x yp
  have b:=a.mul_of_nonneg a (fun _=>norm_nonneg _) (fun _=>norm_nonneg _)
  have c:=a.mul_of_nonneg b (fun _=>norm_nonneg _) (fun _=>mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have E:Summable (fun p:Triple=>‖tripleWeight x y p‖):=by
    simpa [tripleWeight,norm_mul] using c
  exact E.of_norm

theorem true_flux_sum(x:ℝ){y:ℝ}(yp:0<y):
    (∑'p:Triple,tripleWeight x y p)=harmonicTheta x y:=by
  have a:Summable (fun p:Pair=>‖pairAt x y p‖):=weight_summable x yp
  have b:=a.mul_of_nonneg a (fun _=>norm_nonneg _) (fun _=>norm_nonneg _)
  have c:Summable (fun p:Pair×Pair=>pairAt x y p.1*pairAt x y p.2):=by
    apply Summable.of_norm
    simpa [norm_mul] using b
  rw [(triple_summable x yp).tsum_prod]
  have J:(∑'p:Pair×Pair,pairAt x y p.1*pairAt x y p.2)=thetaPair x y*thetaPair x y:=by
    rw [c.tsum_prod]
    simp_rw [tsum_mul_left]
    rw [tsum_mul_right]
    rfl
  unfold tripleWeight
  simp_rw [tsum_mul_left,J]
  rw [tsum_mul_right]
  unfold harmonicTheta thetaPair pairAt
  ring

theorem actual_partition {g y:ℝ}(h:g^2=2*Real.pi/y)(yp:0<y)(x:ℝ):
    (∑'p:Triple,fullHarmonicWeight g x (mFlux p) (nFlux p))=harmonicTheta x y:=by
  simp_rw [literal_factor h yp]
  exact true_flux_sum x yp

#print axioms literal_factor
#print axioms triple_summable
#print axioms actual_partition
end AdS5CFT4.Moduli.TorusMaxwell
