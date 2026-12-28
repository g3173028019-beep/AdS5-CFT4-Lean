import AdS5CFT4.Perturbative.TorusC111TermLaplacian
noncomputable section
namespace AdS5CFT4.Perturbative.Torus
open scoped UpperHalfPlane

theorem cycle_sum_summable{I:Type*}(e:I≃I)(f:I→ℝ)(S:Summable f)(a:ℝ):
    Summable (fun i=>a*(f i+f (e i)+f (e (e i)))):=by
  have R:Summable (fun i=>f (e i)):=e.summable_iff.mpr S
  have R2:Summable (fun i=>f (e (e i))):=e.summable_iff.mpr R
  exact ((S.add R).add R2).mul_left a

theorem cycle_sum{I:Type*}(e:I≃I)(f:I→ℝ)(S:Summable f)(a:ℝ):
    (∑' i,a*(f i+f (e i)+f (e (e i))))=3*a*(∑' i,f i):=by
  have R:Summable (fun i=>f (e i)):=e.summable_iff.mpr S
  have R2:Summable (fun i=>f (e (e i))):=e.summable_iff.mpr R
  rw [tsum_mul_left,(S.add R).tsum_add R2,S.tsum_add R]
  have E1:=e.tsum_eq f
  have E2:=e.tsum_eq (fun i=>f (e i))
  rw [E2,E1]
  ring

def cyclicPair(z:ℍ)(p:Labels×Labels):ℝ:=
  2*(z.im/Real.pi)^3*(keptPair z p+keptPair z (rotatePair p)+keptPair z (rotatePair (rotatePair p)))

theorem cyclicPair_summable(z:ℍ):Summable (cyclicPair z):=
  cycle_sum_summable rotatePair (keptPair z) ((kept_abs_summable z).of_norm) _

theorem cyclicPair_sum(z:ℍ):∑' p,cyclicPair z p=6*(z.im/Real.pi)^3*e3Raw z:=by
  calc
    _=3*(2*(z.im/Real.pi)^3)*(∑' p,keptPair z p):=
      cycle_sum rotatePair (keptPair z) ((kept_abs_summable z).of_norm) _
    _=_:=by rw [kept_pair_sum];ring

theorem laplaceSummand_summable(z:ℍ):Summable (laplaceSummand z):=
  (cyclicPair_summable z).congr (fun p=>(laplaceSummand_eq z p).symm)

theorem laplaceSummand_sum(z:ℍ):∑' p,laplaceSummand z p=6*(z.im/Real.pi)^3*e3Raw z:=
  (tsum_congr (fun p=>laplaceSummand_eq z p)).trans (cyclicPair_sum z)

theorem laplaceSummand_abs_summable(z:ℍ):Summable (fun p=>‖laplaceSummand z p‖):=
  (laplaceSummand_summable z).norm

#print axioms laplaceSummand_sum
#print axioms laplaceSummand_abs_summable
end AdS5CFT4.Perturbative.Torus
