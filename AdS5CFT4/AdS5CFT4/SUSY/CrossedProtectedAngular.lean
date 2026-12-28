import AdS5CFT4.SUSY.CrossedProtectedRWeights

/-! Read the two nontrivial internal angular coefficients on the
actual physical null-source chart, not a label substitution.
The full scalar projector and all 15 unit plane-current generators
are the earlier independently measured angular contractions. -/
noncomputable section
namespace AdS5CFT4.SUSY.LightconeTwistTwo
open RChannel AdS5CFT4.SUSY.PhysicalWard
open AdS5CFT4.Protected.RoundFive
open AdS5CFT4.Protected.MixedExchange
open AdS5CFT4.Protected.MixedExchange.EqualPairR
open AdS5CFT4.Protected.StressWick

lemma source_null(a b:ℂ)(i:Fin 4):scalar (sources a b i) (sources a b i)=0:=by
 change pol (sources a b i) (sources a b i)=0
 unfold sources
 rw [segre_pair]
 simp [bracket,mul_comm]

lemma pairP(a b:ℝ):
 scalar (sources a b 0) (sources a b 1)*scalar (sources a b 2) (sources a b 3)=4:=
 (measured_sources (a:ℂ) (b:ℂ)).1

lemma pairQ(a b:ℝ):
 scalar (sources a b 0) (sources a b 2)*scalar (sources a b 1) (sources a b 3)=
  (4*rs a b:ℝ):=by
 exact congrFun (source_pair_products a b) 1

lemma pairR(a b:ℝ):
 scalar (sources a b 0) (sources a b 3)*scalar (sources a b 1) (sources a b 2)=
  (4*rt a b:ℝ):=by
 exact congrFun (source_pair_products a b) 2

theorem actual_scalar_angular(N:ℕ)(hn:0<N)(a b:ℝ):
 (EqualPair.sewn N 0 (sources a b 0) (sources a b 1) (sources a b 2) (sources a b 3)/16).re=
  physicalOPE N 2*homogeneous 1 (rs a b) (rt a b) 2:=by
 rw [EqualPair.equal_pair_tensor hn _ _ _ _ _ (source_null a b 1) (source_null a b 3)]
 norm_num only [Nat.cast_zero,zero_add,pow_one]
 rw [pairP,pairQ,pairR]
 norm_num [physicalOPE,scalarWeight_read N hn,homogeneous]
 push_cast
 simp only [←Complex.ofReal_ofNat,←Complex.ofReal_mul,←Complex.ofReal_sub,
   ←Complex.ofReal_div,←Complex.ofReal_pow,←Complex.ofReal_natCast,Complex.ofReal_re]
 ring

theorem actual_current_angular(N:ℕ)(a b:ℝ):
 (-(currentWardWeight N:ℂ)*rAngular 0 (sources a b 0) (sources a b 1)
      (sources a b 2) (sources a b 3)/16).re=
  physicalOPE N 1*homogeneous 1 (rs a b) (rt a b) 1:=by
 rw [actual_r_angular]
 norm_num only [Nat.cast_zero,zero_add,pow_one]
 rw [mul_assoc (4:ℂ),pairP,pairQ,pairR]
 norm_num [physicalOPE,homogeneous]
 push_cast
 try simp only [←Complex.ofReal_ofNat,←Complex.ofReal_mul,←Complex.ofReal_sub,
   ←Complex.ofReal_div,←Complex.ofReal_neg,Complex.ofReal_re]
 ring

#print axioms actual_scalar_angular
#print axioms actual_current_angular
end AdS5CFT4.SUSY.LightconeTwistTwo
